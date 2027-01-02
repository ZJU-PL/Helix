//! Rust Ascent reference workloads matching tests/ascent/benchmarks/bench_*.cpp
//! bit-identically (same deterministic LCG generators, same Datalog rules) across
//! all 7 XL industrial-scale axes.
//!
//! Usage: ascent_rust_bench <case> [facts_dir]
//! Prints: RESULT impl=rust case=<case> ms=<wall ms of run()> size=<result size> [...]
#![allow(non_camel_case_types)]
use std::collections::HashMap;
use std::time::Instant;

use ascent::lattice::constant_propagation::ConstPropagation;
use ascent::{ascent, ascent_par, Dual};
use ascent_byods_rels::{eqrel, trrel, trrel_uf};

struct Lcg(u64);
impl Lcg {
   fn next(&mut self) -> u32 {
      self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
      (self.0 >> 33) as u32
   }
}

// ============================================================================
// Axis 1: Doop-Style 1-CFA Context-Sensitive, Field-Sensitive Points-To + CG
// ============================================================================

struct Doop1CfaInput {
   entry_method: Vec<(u32,)>,
   alloc_in: Vec<(u32, u32, u32, u32)>,
   move_in: Vec<(u32, u32, u32)>,
   load_in: Vec<(u32, u32, u32, u32)>,
   store_in: Vec<(u32, u32, u32, u32)>,
   cast_in: Vec<(u32, u32, u32, u32)>,
   subtype: Vec<(u32, u32)>,
   vcall_in: Vec<(u32, u32, u32, u32)>,
   actual_arg: Vec<(u32, u32, u32)>,
   call_ret: Vec<(u32, u32)>,
   dispatch_table: Vec<(u32, u32, u32)>,
   this_var: Vec<(u32, u32)>,
   formal_arg: Vec<(u32, u32, u32)>,
   method_ret: Vec<(u32, u32)>,
}

fn doop_1cfa_program() -> Doop1CfaInput {
   let num_subsystems = 64u32;
   let methods_per_sub = 30u32;
   let vars_per_method = 22u32;
   let num_fields = 8u32;
   let num_sigs = 8u32;
   let mut rng = Lcg(202701);

   let mut entry_method = Vec::new();
   let mut alloc_in = Vec::new();
   let mut move_in = Vec::new();
   let mut load_in = Vec::new();
   let mut store_in = Vec::new();
   let mut cast_in = Vec::new();
   let mut subtype = Vec::new();
   let mut vcall_in = Vec::new();
   let mut actual_arg = Vec::new();
   let mut call_ret = Vec::new();
   let mut dispatch_table = Vec::new();
   let mut this_var = Vec::new();
   let mut formal_arg = Vec::new();
   let mut method_ret = Vec::new();

   let first_concrete = num_subsystems + 1u32;
   for s in 0..num_subsystems {
      subtype.push((1u32 + s, 0u32));
   }
   for s in 0..num_subsystems {
      for k in 0..4u32 {
         let ty = first_concrete + s * 4u32 + k;
         subtype.push((ty, 1u32 + s));
      }
   }

   for s in 0..num_subsystems {
      entry_method.push((s * methods_per_sub + 0u32,));
      entry_method.push((s * methods_per_sub + 1u32,));
   }

   for s in 0..num_subsystems {
      let mbase = s * methods_per_sub;
      for k in 0..4u32 {
         let ty = first_concrete + s * 4u32 + k;
         for sig in 0..num_sigs {
            let target_m = mbase + 2u32 + ((sig * 3u32 + k) % (methods_per_sub - 2u32));
            dispatch_table.push((ty, sig, target_m));
         }
      }
   }

   let mut next_heap = 1u32;
   let mut next_cs = 1u32;

   for s in 0..num_subsystems {
      let mbase = s * methods_per_sub;
      let ty_base = first_concrete + s * 4u32;
      for lm in 0..methods_per_sub {
         let m = mbase + lm;
         let vbase = m * vars_per_method;
         this_var.push((m, vbase + 0));
         formal_arg.push((m, 0u32, vbase + 1));
         formal_arg.push((m, 1u32, vbase + 2));
         method_ret.push((m, vbase + 3));

         for a in 0..2u32 {
            let h = next_heap;
            next_heap += 1;
            let ty = ty_base + ((lm + a * 2u32 + (rng.next() % 2u32)) % 4u32);
            alloc_in.push((m, vbase + 4u32 + a, h, ty));
         }

         move_in.push((m, vbase + 6, vbase + 0));
         move_in.push((m, vbase + 7, vbase + 1));
         move_in.push((m, vbase + 8, vbase + 2));
         move_in.push((m, vbase + 9, vbase + 4));
         move_in.push((m, vbase + 10, vbase + 5));
         move_in.push((m, vbase + 3, vbase + 9));
         move_in.push((m, vbase + 3, vbase + 13));
         for _ in 0..7u32 {
            let src = vbase + (rng.next() % 14u32);
            let dst = vbase + 6u32 + (rng.next() % (vars_per_method - 6u32));
            if src != dst {
               move_in.push((m, dst, src));
            }
         }

         for k in 0..3u32 {
            let src = vbase + (rng.next() % 12u32);
            let dst = vbase + 12u32 + k;
            let target_ty = if k == 0u32 { 1u32 + s } else { ty_base + (rng.next() % 4u32) };
            if src != dst {
               cast_in.push((m, dst, src, target_ty));
            }
         }

         for k in 0..3u32 {
            let base = vbase + if k == 0u32 { 0u32 } else { 4u32 + (k % 2u32) };
            let src = vbase + 6u32 + (rng.next() % 10u32);
            let fld = (lm + k * 3u32) % num_fields;
            store_in.push((m, base, fld, src));
         }

         for k in 0..4u32 {
            let dst = vbase + 13u32 + (k % 8u32);
            let base = vbase + if k == 0u32 { 0u32 } else { rng.next() % 10u32 };
            let fld = (lm + k * 2u32) % num_fields;
            load_in.push((m, dst, base, fld));
         }

         let num_calls = if lm < 20u32 { 3u32 } else { 1u32 };
         for c in 0..num_calls {
            let cs = next_cs;
            next_cs += 1;
            let recv = vbase + if c == 0u32 { 4u32 } else if c == 1u32 { 5u32 } else { 7u32 };
            let sig = (lm / 3u32 + c + 1u32) % num_sigs;
            let arg0 = vbase + 4u32 + (rng.next() % 8u32);
            let arg1 = vbase + 6u32 + (rng.next() % 8u32);
            let retv = vbase + 15u32 + (c % 6u32);
            vcall_in.push((m, cs, recv, sig));
            actual_arg.push((cs, 0u32, arg0));
            actual_arg.push((cs, 1u32, arg1));
            call_ret.push((cs, retv));
         }
      }
   }

   Doop1CfaInput {
      entry_method,
      alloc_in,
      move_in,
      load_in,
      store_in,
      cast_in,
      subtype,
      vcall_in,
      actual_arg,
      call_ret,
      dispatch_table,
      this_var,
      formal_arg,
      method_ret,
   }
}

// ============================================================================
// Axes 2 & 3: XL Field-Sensitive Andersen & XL Steensgaard generators
// ============================================================================

struct AndersenInput {
   alloc: Vec<(u32, u32)>,
   assign: Vec<(u32, u32)>,
   load: Vec<(u32, u32, u32)>,
   store: Vec<(u32, u32, u32)>,
   vcall: Vec<(u32, u32, u32, u32)>,
   dispatch: Vec<(u32, u32, u32, u32)>,
}

fn andersen_program() -> AndersenInput {
   let num_modules = 600u32;
   let vars_per_mod = 160u32;
   let objs_per_mod = 20u32;
   let num_fields = 16u32;
   let num_sigs = 12u32;
   let cluster_size = 6u32;
   let mut rng = Lcg(314159);

   let mut alloc = Vec::new();
   let mut assign = Vec::new();
   let mut load = Vec::new();
   let mut store = Vec::new();
   let mut vcall = Vec::new();
   let mut dispatch = Vec::new();

   for m in 0..num_modules {
      let vbase = m * vars_per_mod;
      let obase = m * objs_per_mod;

      for o in 0..objs_per_mod {
         let obj = obase + o;
         let v = vbase + (o * 7) % vars_per_mod;
         alloc.push((v, obj));
      }

      for i in 0..(vars_per_mod - 1) {
         if i % 16 != 15 {
            assign.push((vbase + i + 1, vbase + i));
         }
      }
      for c in 0..10u32 {
         let start = vbase + (c * 16) % (vars_per_mod - 7);
         assign.push((start, start + 6));
      }
      for _ in 0..85u32 {
         let src = vbase + (rng.next() % vars_per_mod);
         let dst = vbase + (rng.next() % vars_per_mod);
         if src != dst {
            assign.push((dst, src));
         }
      }

      let cluster_start = (m / cluster_size) * cluster_size;
      let cluster_len = cluster_size.min(num_modules - cluster_start);
      for _ in 0..14u32 {
         let target_m = cluster_start + (rng.next() % cluster_len);
         let src = vbase + (rng.next() % vars_per_mod);
         let dst = target_m * vars_per_mod + (rng.next() % vars_per_mod);
         if src != dst {
            assign.push((dst, src));
         }
      }

      for _ in 0..42u32 {
         let base = vbase + (rng.next() % vars_per_mod);
         let src = vbase + (rng.next() % vars_per_mod);
         let f = rng.next() % num_fields;
         store.push((base, f, src));
      }

      for _ in 0..56u32 {
         let dst = vbase + (rng.next() % vars_per_mod);
         let base = vbase + (rng.next() % vars_per_mod);
         let f = rng.next() % num_fields;
         load.push((dst, base, f));
      }

      for o in 0..objs_per_mod {
         let obj = obase + o;
         for t in 0..2u32 {
            let sig = (o + t * 5) % num_sigs;
            let formal = vbase + ((o * 7 + t * 11) % vars_per_mod);
            let mret = vbase + ((o * 7 + t * 11 + 5) % vars_per_mod);
            dispatch.push((obj, sig, formal, mret));
         }
      }

      for _ in 0..32u32 {
         let recv = vbase + (rng.next() % vars_per_mod);
         let sig = rng.next() % num_sigs;
         let actual = vbase + (rng.next() % vars_per_mod);
         let ret = vbase + (rng.next() % vars_per_mod);
         vcall.push((recv, sig, actual, ret));
      }
   }

   AndersenInput { alloc, assign, load, store, vcall, dispatch }
}

struct Facts {
   alloc: Vec<(u32, u32)>,
   assign: Vec<(u32, u32)>,
   load: Vec<(u32, u32, u32)>,
   store: Vec<(u32, u32, u32)>,
}

fn steensgaard_xl() -> Facts {
   let num_clusters = 1800u32;
   let vars_per_cluster = 320u32;
   let num_fields = 96u32;
   let mut rng = Lcg(271828);
   let total_vars = num_clusters * vars_per_cluster;

   let mut alloc = Vec::with_capacity((num_clusters as usize) * 48);
   let mut assign = Vec::with_capacity((num_clusters as usize) * 330);
   let mut load = Vec::with_capacity((num_clusters as usize) * 160);
   let mut store = Vec::with_capacity((num_clusters as usize) * 120);

   for c in 0..num_clusters {
      let vbase = c * vars_per_cluster;
      let obase = total_vars + c * 64;

      for i in 0..48u32 {
         alloc.push((vbase + (i * 6) % vars_per_cluster, obase + (i % 64)));
      }
      for i in 0..(vars_per_cluster - 1) {
         if i % 8 != 7 {
            assign.push((vbase + i + 1, vbase + i));
         }
      }
      for _ in 0..45u32 {
         let a = vbase + (rng.next() % vars_per_cluster);
         let b = vbase + (rng.next() % vars_per_cluster);
         if a != b {
            assign.push((a, b));
         }
      }
      for _ in 0..120u32 {
         let x = vbase + (rng.next() % vars_per_cluster);
         let fld = (c * 5 + rng.next() % 16) % num_fields;
         let y = vbase + (rng.next() % vars_per_cluster);
         store.push((x, fld, y));
      }
      for _ in 0..160u32 {
         let p = vbase + (rng.next() % vars_per_cluster);
         let q = vbase + (rng.next() % vars_per_cluster);
         let fld = (c * 5 + rng.next() % 16) % num_fields;
         load.push((p, q, fld));
      }
      if c % 8 != 7 && c + 1 < num_clusters {
         let next_base = (c + 1) * vars_per_cluster;
         for _ in 0..4u32 {
            let a = vbase + (rng.next() % vars_per_cluster);
            let b = next_base + (rng.next() % vars_per_cluster);
            assign.push((a, b));
         }
      }
   }
   Facts { alloc, assign, load, store }
}

fn read_facts(dir: &str) -> Facts {
   let mut ids: HashMap<String, u32> = HashMap::new();
   let mut intern = |s: &str| -> u32 {
      let n = ids.len() as u32;
      *ids.entry(s.to_string()).or_insert(n)
   };
   let mut read = |name: &str, arity: usize| -> Vec<Vec<u32>> {
      let text = std::fs::read_to_string(format!("{dir}/{name}")).expect("facts file");
      text
         .lines()
         .filter(|l| !l.is_empty())
         .map(|l| {
            let f: Vec<u32> = l.split('\t').map(|s| intern(s)).collect();
            assert_eq!(f.len(), arity);
            f
         })
         .collect()
   };
   let alloc = read("alloc.facts", 2).into_iter().map(|f| (f[0], f[1])).collect();
   let assign = read("assign.facts", 2).into_iter().map(|f| (f[0], f[1])).collect();
   let load = read("load.facts", 3).into_iter().map(|f| (f[0], f[1], f[2])).collect();
   let store = read("store.facts", 3).into_iter().map(|f| (f[0], f[1], f[2])).collect();
   Facts { alloc, assign, load, store }
}

// ============================================================================
// Axis 4: Extreme Adversarial WCOJ + Massive Scale-Free Cyclic Queries
// ============================================================================

struct BowtieInput {
   r: Vec<(u32, u32)>,
   s: Vec<(u32, u32)>,
   t: Vec<(u32, u32)>,
}

fn bowtie_graph(hubs: u32, spokes: u32, cross_per_hub: u32, seed: u64) -> BowtieInput {
   let per_rel = (hubs as usize) * (2 * (spokes as usize) + (cross_per_hub as usize));
   let mut r = Vec::with_capacity(per_rel);
   let mut s = Vec::with_capacity(per_rel);
   let mut t = Vec::with_capacity(per_rel);
   let mut rng = Lcg(seed);

   for h in 0..hubs {
      let base = hubs + h * spokes;
      for i in 0..spokes {
         let sp = base + i;
         r.push((h, sp));
         r.push((sp, h));
         s.push((h, sp));
         s.push((sp, h));
         t.push((h, sp));
         t.push((sp, h));
      }
      let mut add_cross = |rel: &mut Vec<(u32, u32)>| {
         for _ in 0..cross_per_hub {
            let a = base + (rng.next() % spokes);
            let mut b = base + (rng.next() % spokes);
            if b == a {
               b = base + ((a - base + 1) % spokes);
            }
            rel.push((a, b));
         }
      };
      add_cross(&mut t);
      add_cross(&mut r);
      add_cross(&mut s);
   }
   BowtieInput { r, s, t }
}

fn ba_graph(n: u32, m0: u32, m: u32, directed_both: bool, seed: u64) -> Vec<(u32, u32)> {
   let mut rng = Lcg(seed);
   let mut targets = Vec::with_capacity((m0 as usize) * (m0 as usize) + 2 * (n as usize) * (m as usize));
   let mut edges = Vec::with_capacity(
      (if directed_both { 2 } else { 1 })
         * ((m0 as usize) * ((m0 as usize) - 1) / 2 + ((n - m0) as usize) * (m as usize)),
   );

   let emit = |targets: &mut Vec<u32>, edges: &mut Vec<(u32, u32)>, u: u32, v: u32| {
      targets.push(u);
      targets.push(v);
      if directed_both {
         edges.push((u, v));
         edges.push((v, u));
      } else {
         let lo = u.min(v);
         let hi = u.max(v);
         edges.push((lo, hi));
      }
   };

   for u in 0..m0 {
      for v in (u + 1)..m0 {
         emit(&mut targets, &mut edges, u, v);
      }
   }

   let mut picked: Vec<u32> = Vec::with_capacity(m as usize);
   for u in m0..n {
      picked.clear();
      let pool = targets.len() as u32;
      let mut attempts = 0u32;
      while (picked.len() as u32) < m && attempts < m * 16 {
         attempts += 1;
         let cand = targets[(rng.next() % pool) as usize];
         if cand == u {
            continue;
         }
         if !picked.contains(&cand) {
            picked.push(cand);
         }
      }
      for &cand in &picked {
         emit(&mut targets, &mut edges, u, cand);
      }
   }
   edges
}

// ============================================================================
// Axis 5: XL Transitive Closure generators
// ============================================================================

fn chain(n: u32) -> Vec<(u32, u32)> {
   (0..n).map(|x| (x, x + 1)).collect()
}

fn rand_graph(n: u32, m: u32, seed: u64) -> Vec<(u32, u32)> {
   let mut r = Lcg(seed);
   let mut v = Vec::with_capacity(m as usize);
   for _ in 0..m {
      let x = r.next() % n;
      let y = r.next() % n;
      v.push((x, y));
   }
   v
}

fn tc_input(w: &str) -> Vec<(u32, u32)> {
   match w {
      "rand5k" => rand_graph(5000, 15000, 42),
      "chain15k" => chain(15000),
      "rand15k" => rand_graph(15000, 45000, 42),
      "rand20k" => rand_graph(20000, 60000, 99),
      _ => panic!("unknown tc workload {w}"),
   }
}

// ============================================================================
// Axis 6: XL Lattice Fixpoints & Multi-Core Scaling generators
// ============================================================================

fn apsp_graph() -> Vec<(u32, u32, u32)> {
   let n = 2500u32;
   let mut r = Lcg(3);
   let mut v = Vec::with_capacity(25000);
   for _ in 0..25000 {
      let x = r.next() % n;
      let y = r.next() % n;
      let w = r.next() % 100 + 1;
      v.push((x, y, w));
   }
   v
}

fn sssp_graph() -> Vec<(u32, u32, u32)> {
   let n = 200000u32;
   let mut r = Lcg(17);
   let mut v = Vec::with_capacity(1200000);
   for _ in 0..1200000 {
      let x = r.next() % n;
      let y = r.next() % n;
      let w = r.next() % 100 + 1;
      v.push((x, y, w));
   }
   v
}

struct ConstPropInput {
   cfg_edge: Vec<(u32, u32)>,
   call_edge: Vec<(u32, u32, u32, u32)>,
   assign_const: Vec<(u32, u32, i64)>,
   assign_copy: Vec<(u32, u32, u32)>,
   assign_add_const: Vec<(u32, u32, u32, i64)>,
   assign_binop_add: Vec<(u32, u32, u32, u32)>,
   param_map: Vec<(u32, u32, u32)>,
   ret_map: Vec<(u32, u32, u32)>,
}

fn constprop_program() -> ConstPropInput {
   let num_funcs = 50000u32;
   let nodes_per_func = 32u32;
   let vars_per_func = 12u32;
   let mut rng = Lcg(98765);

   let mut cfg_edge = Vec::with_capacity((num_funcs as usize) * ((nodes_per_func + 5) as usize));
   let mut call_edge = Vec::with_capacity((num_funcs as usize) * 2);
   let mut assign_const = Vec::new();
   let mut assign_copy = Vec::new();
   let mut assign_add_const = Vec::new();
   let mut assign_binop_add = Vec::new();
   let mut param_map = Vec::new();
   let mut ret_map = Vec::new();

   for f in 0..num_funcs {
      let pbase = f * nodes_per_func;
      let vbase = f * vars_per_func;
      let exit_pt = pbase + nodes_per_func - 1;

      for i in 0..(nodes_per_func - 1) {
         cfg_edge.push((pbase + i, pbase + i + 1));
      }
      cfg_edge.push((pbase + 2, pbase + 7));
      cfg_edge.push((pbase + 9, pbase + 15));
      cfg_edge.push((pbase + 19, pbase + 26));
      cfg_edge.push((pbase + 23, pbase + 13));

      for v in 0..4u32 {
         let imm = ((f * 13u32 + v * 7u32) % 100u32) as i64;
         assign_const.push((pbase + 0, vbase + v, imm));
      }
      if (f & 1u32) == 0u32 {
         assign_const.push((pbase + 4, vbase + 3u32, 999i64));
      }

      assign_copy.push((pbase + 3, vbase + 4u32, vbase + 0u32));
      assign_copy.push((pbase + 5, vbase + 5u32, vbase + 1u32));
      assign_add_const.push((pbase + 8, vbase + 6u32, vbase + 4u32, 10i64));
      assign_add_const.push((pbase + 11, vbase + 7u32, vbase + 5u32, -3i64));
      assign_const.push((pbase + 10, vbase + 8u32, 0i64));
      assign_add_const.push((pbase + 17, vbase + 8u32, vbase + 8u32, 1i64));

      assign_binop_add.push((pbase + 14, vbase + 9u32, vbase + 6u32, vbase + 7u32));
      assign_binop_add.push((pbase + 20, vbase + 10u32, vbase + 9u32, vbase + 2u32));
      assign_binop_add.push((pbase + 27, vbase + 11u32, vbase + 10u32, vbase + 3u32));
      assign_copy.push((exit_pt, vbase + 0u32, vbase + 10u32));

      for c in 0..2u32 {
         let call_pt = pbase + 6u32 + c * 11u32;
         let ret_pt = call_pt + 1u32;
         let stride = 1u32 + (rng.next() % 16u32);
         let callee = (f + stride) % num_funcs;
         let callee_entry = callee * nodes_per_func;
         let callee_exit = callee_entry + nodes_per_func - 1;
         let cvbase = callee * vars_per_func;
         call_edge.push((call_pt, callee_entry, callee_exit, ret_pt));
         param_map.push((call_pt, vbase + ((c * 2u32) % vars_per_func), cvbase + 1u32));
         param_map.push((call_pt, vbase + ((c * 2u32 + 4u32) % vars_per_func), cvbase + 2u32));
         ret_map.push((call_pt, cvbase + 10u32, vbase + ((5u32 + c) % vars_per_func)));
      }
   }

   ConstPropInput {
      cfg_edge,
      call_edge,
      assign_const,
      assign_copy,
      assign_add_const,
      assign_binop_add,
      param_map,
      ret_map,
   }
}

// ============================================================================
// Axis 7: XL Magic Sets & XL Dilworth Covering (5-column, 1.5M x 10 queries)
// ============================================================================

struct MagicDepInput {
   dep_edge: Vec<(u32, u32)>,
   taint_tag: Vec<(u32, u32)>,
}

fn xl_magic_dep_graph() -> MagicDepInput {
   let num_modules = 400u32;
   let mod_size = 500u32;
   let deg = 5u32;
   let mut rng = Lcg(77);
   let total_nodes = num_modules * mod_size;
   let mut dep_edge = Vec::with_capacity((total_nodes as usize) * (deg as usize));
   let mut taint_tag = Vec::with_capacity((total_nodes / 5) as usize);

   for m in 0..num_modules {
      let base = m * mod_size;
      for i in 0..(mod_size - 1) {
         let u = base + i;
         dep_edge.push((u, u + 1));
         let rem = mod_size - 1 - i;
         let span = rem.min(40);
         for _ in 1..deg {
            let step = 1 + (rng.next() % span);
            dep_edge.push((u, u + step));
         }
         if (u % 5u32) == 0u32 {
            taint_tag.push((u, rng.next() % 16u32));
         }
      }
   }
   MagicDepInput { dep_edge, taint_tag }
}

struct Covering5Input {
   fact5: Vec<(u32, u32, u32, u32, u32)>,
   q0: Vec<(u32,)>,
   q01: Vec<(u32, u32)>,
   q012: Vec<(u32, u32, u32)>,
   q0123: Vec<(u32, u32, u32, u32)>,
   q1: Vec<(u32,)>,
   q12: Vec<(u32, u32)>,
   q123: Vec<(u32, u32, u32)>,
   q2: Vec<(u32,)>,
   q23: Vec<(u32, u32)>,
   q234: Vec<(u32, u32, u32)>,
}

fn covering5_dataset() -> Covering5Input {
   let num_facts = 2000000u32;
   let num_probes = 200000u32;
   let dom = 250000u32;
   let mut rng = Lcg(12345);
   let mut fact5 = Vec::with_capacity(num_facts as usize);

   for _ in 0..num_facts {
      let a = rng.next() % dom;
      let b = (a * 3u32 + (rng.next() % 8u32)) % dom;
      let c = (b * 5u32 + (rng.next() % 8u32)) % dom;
      let d = (c * 7u32 + (rng.next() % 8u32)) % dom;
      let e = (d * 11u32 + (rng.next() % 8u32)) % dom;
      fact5.push((a, b, c, d, e));
   }

   let mut q0 = Vec::with_capacity(num_probes as usize);
   let mut q01 = Vec::with_capacity(num_probes as usize);
   let mut q012 = Vec::with_capacity(num_probes as usize);
   let mut q0123 = Vec::with_capacity(num_probes as usize);
   let mut q1 = Vec::with_capacity(num_probes as usize);
   let mut q12 = Vec::with_capacity(num_probes as usize);
   let mut q123 = Vec::with_capacity(num_probes as usize);
   let mut q2 = Vec::with_capacity(num_probes as usize);
   let mut q23 = Vec::with_capacity(num_probes as usize);
   let mut q234 = Vec::with_capacity(num_probes as usize);

   for i in 0..num_probes {
      let (a, b, c, d, e) = fact5[(rng.next() % num_facts) as usize];
      let bump = if (i & 1) != 0 { 5000u32 } else { 0u32 };
      q0.push(((a + bump) % dom,));
      q1.push(((b + bump) % dom,));
      q2.push(((c + bump) % dom,));
      q01.push((a, (b + bump) % dom));
      q012.push((a, b, (c + bump) % dom));
      q0123.push((a, b, c, (d + bump) % dom));
      q12.push((b, (c + bump) % dom));
      q123.push((b, c, (d + bump) % dom));
      q23.push((c, (d + bump) % dom));
      q234.push((c, d, (e + bump) % dom));
   }
   Covering5Input { fact5, q0, q01, q012, q0123, q1, q12, q123, q2, q23, q234 }
}

// ============================================================================
// Ascent programs
// ============================================================================

ascent! {
   struct Doop1CfaSerial;
   relation entry_method(u32);
   relation alloc_in(u32, u32, u32, u32);
   relation move_in(u32, u32, u32);
   relation load_in(u32, u32, u32, u32);
   relation store_in(u32, u32, u32, u32);
   relation cast_in(u32, u32, u32, u32);
   relation subtype(u32, u32);
   relation vcall_in(u32, u32, u32, u32);
   relation actual_arg(u32, u32, u32);
   relation call_ret(u32, u32);
   relation dispatch_table(u32, u32, u32);
   relation this_var(u32, u32);
   relation formal_arg(u32, u32, u32);
   relation method_ret(u32, u32);

   relation sub_closure(u32, u32);
   relation heap_type(u32, u32);
   sub_closure(t, t) <-- subtype(t, _);
   sub_closure(t, t) <-- subtype(_, t);
   sub_closure(a, b) <-- subtype(a, b);
   sub_closure(a, c) <-- subtype(a, b), sub_closure(b, c);
   heap_type(h, ty) <-- alloc_in(_, _, h, ty);

   relation reachable(u32, u32);
   relation var_pts(u32, u32, u32, u32);
   relation field_pts(u32, u32, u32, u32, u32);
   relation call_graph(u32, u32, u32, u32);

   reachable(0u32, m) <-- entry_method(m);
   var_pts(ctx, v, ctx, h) <-- reachable(ctx, m), alloc_in(m, v, h, _);
   var_pts(ctx, dst, hctx, h) <-- reachable(ctx, m), move_in(m, dst, src), var_pts(ctx, src, hctx, h);
   var_pts(ctx, dst, hctx, h) <--
      reachable(ctx, m), cast_in(m, dst, src, ty), var_pts(ctx, src, hctx, h),
      heap_type(h, hty), sub_closure(hty, ty);
   field_pts(bhctx, bh, fld, vhctx, vh) <--
      reachable(ctx, m), store_in(m, base, fld, src),
      var_pts(ctx, base, bhctx, bh), var_pts(ctx, src, vhctx, vh);
   var_pts(ctx, dst, thctx, th) <--
      reachable(ctx, m), load_in(m, dst, base, fld),
      var_pts(ctx, base, bhctx, bh), field_pts(bhctx, bh, fld, thctx, th);
   call_graph(ctx, cs, cs, target_m) <--
      reachable(ctx, m), vcall_in(m, cs, recv, sig), var_pts(ctx, recv, _, h),
      heap_type(h, ty), dispatch_table(ty, sig, target_m);
   reachable(mctx, target_m) <-- call_graph(_, _, mctx, target_m);
   var_pts(cs, tv, hctx, h) <--
      reachable(ctx, m), vcall_in(m, cs, recv, sig), var_pts(ctx, recv, hctx, h),
      heap_type(h, ty), dispatch_table(ty, sig, target_m), this_var(target_m, tv);
   var_pts(mctx, fv, hctx, h) <--
      call_graph(cctx, cs, mctx, target_m), actual_arg(cs, idx, av),
      formal_arg(target_m, idx, fv), var_pts(cctx, av, hctx, h);
   var_pts(cctx, rv, hctx, h) <--
      call_graph(cctx, cs, mctx, target_m), call_ret(cs, rv),
      method_ret(target_m, mrv), var_pts(mctx, mrv, hctx, h);
}

ascent_par! {
   struct Doop1CfaPar;
   relation entry_method(u32);
   relation alloc_in(u32, u32, u32, u32);
   relation move_in(u32, u32, u32);
   relation load_in(u32, u32, u32, u32);
   relation store_in(u32, u32, u32, u32);
   relation cast_in(u32, u32, u32, u32);
   relation subtype(u32, u32);
   relation vcall_in(u32, u32, u32, u32);
   relation actual_arg(u32, u32, u32);
   relation call_ret(u32, u32);
   relation dispatch_table(u32, u32, u32);
   relation this_var(u32, u32);
   relation formal_arg(u32, u32, u32);
   relation method_ret(u32, u32);

   relation sub_closure(u32, u32);
   relation heap_type(u32, u32);
   sub_closure(t, t) <-- subtype(t, _);
   sub_closure(t, t) <-- subtype(_, t);
   sub_closure(a, b) <-- subtype(a, b);
   sub_closure(a, c) <-- subtype(a, b), sub_closure(b, c);
   heap_type(h, ty) <-- alloc_in(_, _, h, ty);

   relation reachable(u32, u32);
   relation var_pts(u32, u32, u32, u32);
   relation field_pts(u32, u32, u32, u32, u32);
   relation call_graph(u32, u32, u32, u32);

   reachable(0u32, m) <-- entry_method(m);
   var_pts(ctx, v, ctx, h) <-- reachable(ctx, m), alloc_in(m, v, h, _);
   var_pts(ctx, dst, hctx, h) <-- reachable(ctx, m), move_in(m, dst, src), var_pts(ctx, src, hctx, h);
   var_pts(ctx, dst, hctx, h) <--
      reachable(ctx, m), cast_in(m, dst, src, ty), var_pts(ctx, src, hctx, h),
      heap_type(h, hty), sub_closure(hty, ty);
   field_pts(bhctx, bh, fld, vhctx, vh) <--
      reachable(ctx, m), store_in(m, base, fld, src),
      var_pts(ctx, base, bhctx, bh), var_pts(ctx, src, vhctx, vh);
   var_pts(ctx, dst, thctx, th) <--
      reachable(ctx, m), load_in(m, dst, base, fld),
      var_pts(ctx, base, bhctx, bh), field_pts(bhctx, bh, fld, thctx, th);
   call_graph(ctx, cs, cs, target_m) <--
      reachable(ctx, m), vcall_in(m, cs, recv, sig), var_pts(ctx, recv, _, h),
      heap_type(h, ty), dispatch_table(ty, sig, target_m);
   reachable(mctx, target_m) <-- call_graph(_, _, mctx, target_m);
   var_pts(cs, tv, hctx, h) <--
      reachable(ctx, m), vcall_in(m, cs, recv, sig), var_pts(ctx, recv, hctx, h),
      heap_type(h, ty), dispatch_table(ty, sig, target_m), this_var(target_m, tv);
   var_pts(mctx, fv, hctx, h) <--
      call_graph(cctx, cs, mctx, target_m), actual_arg(cs, idx, av),
      formal_arg(target_m, idx, fv), var_pts(cctx, av, hctx, h);
   var_pts(cctx, rv, hctx, h) <--
      call_graph(cctx, cs, mctx, target_m), call_ret(cs, rv),
      method_ret(target_m, mrv), var_pts(mctx, mrv, hctx, h);
}

ascent! {
   struct AndersenDefault;
   relation alloc(u32, u32);
   relation assign(u32, u32);
   relation load(u32, u32, u32);
   relation store(u32, u32, u32);
   relation vcall(u32, u32, u32, u32);
   relation dispatch(u32, u32, u32, u32);

   relation edge(u32, u32);
   relation pts(u32, u32);
   relation fpts(u32, u32, u32);

   edge(src, dst) <-- assign(dst, src);
   pts(v, o) <-- alloc(v, o);
   pts(dst, o) <-- pts(src, o), edge(src, dst);
   fpts(o1, f, o2) <-- store(base, f, src), pts(base, o1), pts(src, o2);
   pts(dst, o2) <-- load(dst, base, f), pts(base, o1), fpts(o1, f, o2);
   edge(actual, formal) <-- vcall(recv, sig, actual, _), pts(recv, o), dispatch(o, sig, formal, _);
   edge(mret, ret) <-- vcall(recv, sig, _, ret), pts(recv, o), dispatch(o, sig, _, mret);
}
ascent_par! {
   struct AndersenDefaultPar;
   relation alloc(u32, u32);
   relation assign(u32, u32);
   relation load(u32, u32, u32);
   relation store(u32, u32, u32);
   relation vcall(u32, u32, u32, u32);
   relation dispatch(u32, u32, u32, u32);

   relation edge(u32, u32);
   relation pts(u32, u32);
   relation fpts(u32, u32, u32);

   edge(src, dst) <-- assign(dst, src);
   pts(v, o) <-- alloc(v, o);
   pts(dst, o) <-- pts(src, o), edge(src, dst);
   fpts(o1, f, o2) <-- store(base, f, src), pts(base, o1), pts(src, o2);
   pts(dst, o2) <-- load(dst, base, f), pts(base, o1), fpts(o1, f, o2);
   edge(actual, formal) <-- vcall(recv, sig, actual, _), pts(recv, o), dispatch(o, sig, formal, _);
   edge(mret, ret) <-- vcall(recv, sig, _, ret), pts(recv, o), dispatch(o, sig, _, mret);
}
ascent! {
   struct AndersenTrrelUf;
   relation alloc(u32, u32);
   relation assign(u32, u32);
   relation load(u32, u32, u32);
   relation store(u32, u32, u32);
   relation vcall(u32, u32, u32, u32);
   relation dispatch(u32, u32, u32, u32);

   #[ds(trrel_uf)]
   relation flows(u32, u32);
   relation origin_pts(u32, u32);
   relation pts(u32, u32);
   relation fpts(u32, u32, u32);

   flows(src, dst) <-- assign(dst, src);
   origin_pts(v, o) <-- alloc(v, o);
   pts(v, o) <-- origin_pts(v, o);
   pts(dst, o) <-- origin_pts(src, o), flows(src, dst);
   fpts(o1, f, o2) <-- store(base, f, src), pts(base, o1), pts(src, o2);
   origin_pts(dst, o2) <-- load(dst, base, f), pts(base, o1), fpts(o1, f, o2);
   flows(actual, formal) <-- vcall(recv, sig, actual, _), pts(recv, o), dispatch(o, sig, formal, _);
   flows(mret, ret) <-- vcall(recv, sig, _, ret), pts(recv, o), dispatch(o, sig, _, mret);
}
ascent! {
   struct SteensEqrel;
   relation alloc(u32, u32);
   relation assign(u32, u32);
   relation load(u32, u32, u32);
   relation store(u32, u32, u32);
   #[ds(eqrel)]
   relation vpt(u32, u32);
   vpt(x, y) <-- assign(x, y);
   vpt(x, y) <-- alloc(x, y);
   vpt(y, p) <-- store(x, f, y), load(p, q, f), vpt(x, q);
}

ascent! {
   struct BowtieTri;
   relation r(u32, u32);
   relation s(u32, u32);
   relation t(u32, u32);
   relation tri(u32, u32, u32);
   tri(x, y, z) <-- r(x, y), s(y, z), t(z, x);
}
ascent! {
   struct Triangles;
   relation e(u32, u32);
   relation triangle(u32, u32, u32);
   triangle(x, y, z) <-- e(x, y), e(y, z), e(z, x);
}
ascent! {
   struct Clique4;
   relation ce(u32, u32);
   relation clique4(u32, u32, u32, u32);
   clique4(a, b, c, d) <-- ce(a, b), ce(a, c), ce(b, c), ce(a, d), ce(b, d), ce(c, d);
}
ascent! {
   struct Clique5;
   relation c5e(u32, u32);
   relation clique5(u32, u32, u32, u32, u32);
   clique5(a, b, c, d, f) <--
      c5e(a, b), c5e(a, c), c5e(b, c),
      c5e(a, d), c5e(b, d), c5e(c, d),
      c5e(a, f), c5e(b, f), c5e(c, f), c5e(d, f);
}

ascent! {
   struct TcDefault;
   relation inp(u32, u32);
   relation tc(u32, u32);
   tc(x, y) <-- inp(x, y);
   tc(x, z) <-- inp(x, y), tc(y, z);
}
ascent! {
   struct TcTrrel;
   relation inp(u32, u32);
   #[ds(trrel)]
   relation tc(u32, u32);
   tc(x, y) <-- inp(x, y);
}
ascent! {
   struct TcTrrelUf;
   relation inp(u32, u32);
   #[ds(trrel_uf)]
   relation tc(u32, u32);
   tc(x, y) <-- inp(x, y);
}

ascent! {
   struct ApspSerial;
   relation edge(u32, u32, u32);
   lattice sp(u32, u32, Dual<u32>);
   sp(x, y, Dual(*w)) <-- edge(x, y, w);
   sp(x, z, Dual(w + l)) <-- edge(x, y, w), sp(y, z, ?Dual(l));
}
ascent_par! {
   struct ApspPar;
   relation edge(u32, u32, u32);
   lattice sp(u32, u32, Dual<u32>);
   sp(x, y, Dual(*w)) <-- edge(x, y, w);
   sp(x, z, Dual(w + l)) <-- edge(x, y, w), sp(y, z, ?Dual(l));
}
ascent! {
   struct SsspSerial;
   relation edge(u32, u32, u32);
   relation source(u32);
   lattice dist(u32, u32, Dual<u32>);
   dist(s, s, Dual(0u32)) <-- source(s);
   dist(s, y, Dual(d + w)) <-- dist(s, x, ?Dual(d)), edge(x, y, w);
}
ascent_par! {
   struct SsspPar;
   relation edge(u32, u32, u32);
   relation source(u32);
   lattice dist(u32, u32, Dual<u32>);
   dist(s, s, Dual(0u32)) <-- source(s);
   dist(s, y, Dual(d + w)) <-- dist(s, x, ?Dual(d)), edge(x, y, w);
}
ascent! {
   struct ConstPropSerial;
   relation cfg_edge(u32, u32);
   relation call_edge(u32, u32, u32, u32);
   relation assign_const(u32, u32, i64);
   relation assign_copy(u32, u32, u32);
   relation assign_add_const(u32, u32, u32, i64);
   relation assign_binop_add(u32, u32, u32, u32);
   relation param_map(u32, u32, u32);
   relation ret_map(u32, u32, u32);
   lattice val(u32, u32, ConstPropagation<i64>);

   val(pt, v, ConstPropagation::Constant(*c)) <-- assign_const(pt, v, c);
   val(v, var, cp) <-- val(u, var, cp), cfg_edge(u, v);
   val(pt, dst, cp) <-- assign_copy(pt, dst, src), val(pt, src, cp);
   val(pt, dst, ConstPropagation::Constant(c + d)) <--
      assign_add_const(pt, dst, src, d), val(pt, src, ?ConstPropagation::Constant(c));
   val(pt, dst, ConstPropagation::Top) <--
      assign_add_const(pt, dst, src, _), val(pt, src, cp), if matches!(cp, ConstPropagation::Top);
   val(pt, dst, ConstPropagation::Constant(a + b)) <--
      assign_binop_add(pt, dst, x, y),
      val(pt, x, ?ConstPropagation::Constant(a)),
      val(pt, y, ?ConstPropagation::Constant(b));
   val(pt, dst, ConstPropagation::Top) <--
      assign_binop_add(pt, dst, x, _), val(pt, x, cp), if matches!(cp, ConstPropagation::Top);
   val(pt, dst, ConstPropagation::Top) <--
      assign_binop_add(pt, dst, _, y), val(pt, y, cp), if matches!(cp, ConstPropagation::Top);
   val(entry, fv, cp) <--
      call_edge(cpt, entry, _, _), param_map(cpt, av, fv), val(cpt, av, cp);
   val(ret_pt, rv, cp) <--
      call_edge(cpt, _, exit_pt, ret_pt), ret_map(cpt, mrv, rv), val(exit_pt, mrv, cp);
}
ascent_par! {
   struct ConstPropPar;
   relation cfg_edge(u32, u32);
   relation call_edge(u32, u32, u32, u32);
   relation assign_const(u32, u32, i64);
   relation assign_copy(u32, u32, u32);
   relation assign_add_const(u32, u32, u32, i64);
   relation assign_binop_add(u32, u32, u32, u32);
   relation param_map(u32, u32, u32);
   relation ret_map(u32, u32, u32);
   lattice val(u32, u32, ConstPropagation<i64>);

   val(pt, v, ConstPropagation::Constant(*c)) <-- assign_const(pt, v, c);
   val(v, var, cp) <-- val(u, var, cp), cfg_edge(u, v);
   val(pt, dst, cp) <-- assign_copy(pt, dst, src), val(pt, src, cp);
   val(pt, dst, ConstPropagation::Constant(c + d)) <--
      assign_add_const(pt, dst, src, d), val(pt, src, ?ConstPropagation::Constant(c));
   val(pt, dst, ConstPropagation::Top) <--
      assign_add_const(pt, dst, src, _), val(pt, src, cp), if matches!(cp, ConstPropagation::Top);
   val(pt, dst, ConstPropagation::Constant(a + b)) <--
      assign_binop_add(pt, dst, x, y),
      val(pt, x, ?ConstPropagation::Constant(a)),
      val(pt, y, ?ConstPropagation::Constant(b));
   val(pt, dst, ConstPropagation::Top) <--
      assign_binop_add(pt, dst, x, _), val(pt, x, cp), if matches!(cp, ConstPropagation::Top);
   val(pt, dst, ConstPropagation::Top) <--
      assign_binop_add(pt, dst, _, y), val(pt, y, cp), if matches!(cp, ConstPropagation::Top);
   val(entry, fv, cp) <--
      call_edge(cpt, entry, _, _), param_map(cpt, av, fv), val(cpt, av, cp);
   val(ret_pt, rv, cp) <--
      call_edge(cpt, _, exit_pt, ret_pt), ret_map(cpt, mrv, rv), val(exit_pt, mrv, cp);
}

ascent! {
   struct MagicReachFull;
   relation dep_edge(u32, u32);
   relation taint_tag(u32, u32);
   relation reach(u32, u32);
   reach(x, y) <-- dep_edge(x, y);
   reach(x, z) <-- reach(x, y), dep_edge(y, z);
   relation impact(u32);
   impact(y) <-- reach(0u32, y);
   relation impact_taint(u32, u32);
   impact_taint(y, tag) <-- reach(0u32, y), taint_tag(y, tag);
   relation upstream(u32);
   upstream(x) <-- reach(x, 199999u32);
}

ascent! {
   struct Covering5Default;
   relation fact5(u32, u32, u32, u32, u32);
   relation q0(u32);
   relation q01(u32, u32);
   relation q012(u32, u32, u32);
   relation q0123(u32, u32, u32, u32);
   relation q1(u32);
   relation q12(u32, u32);
   relation q123(u32, u32, u32);
   relation q2(u32);
   relation q23(u32, u32);
   relation q234(u32, u32, u32);

   relation r0(u32, u32);
   relation r01(u32, u32);
   relation r012(u32, u32);
   relation r0123(u32, u32);
   relation r1(u32, u32);
   relation r12(u32, u32);
   relation r123(u32, u32);
   relation r2(u32, u32);
   relation r23(u32, u32);
   relation r234(u32, u32);

   r0(a, b) <-- q0(a), fact5(a, b, _, _, _);
   r01(a, c) <-- q01(a, b), fact5(a, b, c, _, _);
   r012(a, d) <-- q012(a, b, c), fact5(a, b, c, d, _);
   r0123(a, e) <-- q0123(a, b, c, d), fact5(a, b, c, d, e);
   r1(b, c) <-- q1(b), fact5(_, b, c, _, _);
   r12(b, d) <-- q12(b, c), fact5(_, b, c, d, _);
   r123(b, e) <-- q123(b, c, d), fact5(_, b, c, d, e);
   r2(c, d) <-- q2(c), fact5(_, _, c, d, _);
   r23(c, e) <-- q23(c, d), fact5(_, _, c, d, e);
   r234(a, c) <-- q234(c, d, e), fact5(a, _, c, d, e);
}

fn report(case: &str, ms: f64, size: usize, extra: &str) {
   if extra.is_empty() {
      println!("RESULT impl=rust case={case} ms={ms:.3} size={size}");
   } else {
      println!("RESULT impl=rust case={case} ms={ms:.3} size={size} {extra}");
   }
}

macro_rules! timed {
   ($prog: ident) => {{
      let t = Instant::now();
      $prog.run();
      t.elapsed().as_secs_f64() * 1000.0
   }};
}

fn main() {
   let args: Vec<String> = std::env::args().collect();
   let case = args.get(1).map(|s| s.as_str()).unwrap_or("list");
   let facts_dir = args.get(2).cloned().unwrap_or_else(|| {
      "/Users/rainoftime/Downloads/ascent/byods/ascent-byods-rels/examples/steensgaard/openjdk_javalang_steensgaard".into()
   });

   match case {
      "doop_1cfa_serial" => {
         let inp = doop_1cfa_program();
         let mut p = Doop1CfaSerial::default();
         p.entry_method = inp.entry_method;
         p.alloc_in = inp.alloc_in;
         p.move_in = inp.move_in;
         p.load_in = inp.load_in;
         p.store_in = inp.store_in;
         p.cast_in = inp.cast_in;
         p.subtype = inp.subtype;
         p.vcall_in = inp.vcall_in;
         p.actual_arg = inp.actual_arg;
         p.call_ret = inp.call_ret;
         p.dispatch_table = inp.dispatch_table;
         p.this_var = inp.this_var;
         p.formal_arg = inp.formal_arg;
         p.method_ret = inp.method_ret;
         let ms = timed!(p);
         let vpts = p.var_pts.len();
         let fpts = p.field_pts.len();
         report(
            case,
            ms,
            vpts + fpts,
            &format!("vpts={vpts} fpts={fpts} cg={} reach={}", p.call_graph.len(), p.reachable.len()),
         );
      }
      "doop_1cfa_par" => {
         let inp = doop_1cfa_program();
         let mut p = Doop1CfaPar::default();
         p.entry_method = inp.entry_method.into_iter().collect();
         p.alloc_in = inp.alloc_in.into_iter().collect();
         p.move_in = inp.move_in.into_iter().collect();
         p.load_in = inp.load_in.into_iter().collect();
         p.store_in = inp.store_in.into_iter().collect();
         p.cast_in = inp.cast_in.into_iter().collect();
         p.subtype = inp.subtype.into_iter().collect();
         p.vcall_in = inp.vcall_in.into_iter().collect();
         p.actual_arg = inp.actual_arg.into_iter().collect();
         p.call_ret = inp.call_ret.into_iter().collect();
         p.dispatch_table = inp.dispatch_table.into_iter().collect();
         p.this_var = inp.this_var.into_iter().collect();
         p.formal_arg = inp.formal_arg.into_iter().collect();
         p.method_ret = inp.method_ret.into_iter().collect();
         let ms = timed!(p);
         let vpts = p.var_pts.len();
         let fpts = p.field_pts.len();
         report(
            case,
            ms,
            vpts + fpts,
            &format!("vpts={vpts} fpts={fpts} cg={} reach={}", p.call_graph.len(), p.reachable.len()),
         );
      }
      "andersen_xl_default" => {
         let inp = andersen_program();
         let mut p = AndersenDefault::default();
         p.alloc = inp.alloc;
         p.assign = inp.assign;
         p.load = inp.load;
         p.store = inp.store;
         p.vcall = inp.vcall;
         p.dispatch = inp.dispatch;
         let ms = timed!(p);
         report(case, ms, p.pts.len(), &format!("fpts={}", p.fpts.len()));
      }
      "andersen_xl_default_par" => {
         let inp = andersen_program();
         let mut p = AndersenDefaultPar::default();
         p.alloc = inp.alloc.into_iter().collect();
         p.assign = inp.assign.into_iter().collect();
         p.load = inp.load.into_iter().collect();
         p.store = inp.store.into_iter().collect();
         p.vcall = inp.vcall.into_iter().collect();
         p.dispatch = inp.dispatch.into_iter().collect();
         let ms = timed!(p);
         report(case, ms, p.pts.len(), &format!("fpts={}", p.fpts.len()));
      }
      "andersen_xl_trrel_uf" => {
         let inp = andersen_program();
         let mut p = AndersenTrrelUf::default();
         p.alloc = inp.alloc;
         p.assign = inp.assign;
         p.load = inp.load;
         p.store = inp.store;
         p.vcall = inp.vcall;
         p.dispatch = inp.dispatch;
         let ms = timed!(p);
         report(case, ms, p.pts.len(), &format!("fpts={}", p.fpts.len()));
      }
      "steens_xl_eqrel" => {
         let f = steensgaard_xl();
         let mut p = SteensEqrel::default();
         p.alloc = f.alloc;
         p.assign = f.assign;
         p.load = f.load;
         p.store = f.store;
         let ms = timed!(p);
         report(case, ms, p.__vpt_ind_common.count_exact(), "");
      }
      "steens_openjdk_eqrel" => {
         let f = read_facts(&facts_dir);
         let mut p = SteensEqrel::default();
         p.alloc = f.alloc;
         p.assign = f.assign;
         p.load = f.load;
         p.store = f.store;
         let ms = timed!(p);
         report(case, ms, p.__vpt_ind_common.count_exact(), "");
      }
      "bowtie_xl_hash" => {
         let inp = bowtie_graph(20, 14000, 500, 101);
         let mut p = BowtieTri::default();
         p.r = inp.r;
         p.s = inp.s;
         p.t = inp.t;
         let ms = timed!(p);
         report(case, ms, p.tri.len(), "");
      }
      "ba_triangles_xl_hash" => {
         let mut p = Triangles::default();
         p.e = ba_graph(180000, 24, 12, true, 7);
         let ms = timed!(p);
         report(case, ms, p.triangle.len(), "");
      }
      "ba_clique4_xl_hash" => {
         let mut p = Clique4::default();
         p.ce = ba_graph(150000, 24, 18, false, 11);
         let ms = timed!(p);
         report(case, ms, p.clique4.len(), "");
      }
      "ba_clique5_xl_hash" => {
         let mut p = Clique5::default();
         p.c5e = ba_graph(120000, 28, 20, false, 13);
         let ms = timed!(p);
         report(case, ms, p.clique5.len(), "");
      }
      c if c.starts_with("tc_") => {
         let rest = &c[3..];
         let (w, mode) = if let Some(x) = rest.strip_suffix("_default") {
            (x, "default")
         } else if let Some(x) = rest.strip_suffix("_trrel_uf") {
            (x, "trrel_uf")
         } else if let Some(x) = rest.strip_suffix("_trrel") {
            (x, "trrel")
         } else {
            eprintln!("unknown tc case {c}");
            std::process::exit(2);
         };
         match mode {
            "default" => {
               let mut p = TcDefault::default();
               p.inp = tc_input(w);
               let ms = timed!(p);
               report(case, ms, p.tc.len(), "");
            }
            "trrel" => {
               let mut p = TcTrrel::default();
               p.inp = tc_input(w);
               let ms = timed!(p);
               let n = match &p.__tc_ind_common {
                  ascent_byods_rels::trrel_binary_ind::TrRelIndCommon::New { rel, .. } => rel.count_exact(),
                  ascent_byods_rels::trrel_binary_ind::TrRelIndCommon::Old { rel, .. } => rel.count_exact(),
               };
               report(case, ms, n, "");
            }
            "trrel_uf" => {
               let mut p = TcTrrelUf::default();
               p.inp = tc_input(w);
               let ms = timed!(p);
               report(case, ms, p.__tc_ind_common.count_exact(), "");
            }
            _ => unreachable!(),
         }
      }
      "apsp_xl_serial" => {
         let mut p = ApspSerial::default();
         p.edge = apsp_graph();
         let ms = timed!(p);
         report(case, ms, p.sp.len(), "");
      }
      "apsp_xl_par" => {
         let mut p = ApspPar::default();
         p.edge = apsp_graph().into_iter().collect();
         let ms = timed!(p);
         report(case, ms, p.sp.len(), "");
      }
      "sssp_xl_serial" => {
         let mut p = SsspSerial::default();
         p.edge = sssp_graph();
         p.source = (0..64u32).map(|s| (s,)).collect();
         let ms = timed!(p);
         report(case, ms, p.dist.len(), "");
      }
      "sssp_xl_par" => {
         let mut p = SsspPar::default();
         p.edge = sssp_graph().into_iter().collect();
         p.source = (0..64u32).map(|s| (s,)).collect();
         let ms = timed!(p);
         report(case, ms, p.dist.len(), "");
      }
      "constprop_xl_serial" => {
         let inp = constprop_program();
         let mut p = ConstPropSerial::default();
         p.cfg_edge = inp.cfg_edge;
         p.call_edge = inp.call_edge;
         p.assign_const = inp.assign_const;
         p.assign_copy = inp.assign_copy;
         p.assign_add_const = inp.assign_add_const;
         p.assign_binop_add = inp.assign_binop_add;
         p.param_map = inp.param_map;
         p.ret_map = inp.ret_map;
         let ms = timed!(p);
         report(case, ms, p.val.len(), "");
      }
      "constprop_xl_par" => {
         let inp = constprop_program();
         let mut p = ConstPropPar::default();
         p.cfg_edge = inp.cfg_edge.into_iter().collect();
         p.call_edge = inp.call_edge.into_iter().collect();
         p.assign_const = inp.assign_const.into_iter().collect();
         p.assign_copy = inp.assign_copy.into_iter().collect();
         p.assign_add_const = inp.assign_add_const.into_iter().collect();
         p.assign_binop_add = inp.assign_binop_add.into_iter().collect();
         p.param_map = inp.param_map.into_iter().collect();
         p.ret_map = inp.ret_map.into_iter().collect();
         let ms = timed!(p);
         report(case, ms, p.val.len(), "");
      }
      "magic_xl_full" => {
         let inp = xl_magic_dep_graph();
         let mut p = MagicReachFull::default();
         p.dep_edge = inp.dep_edge;
         p.taint_tag = inp.taint_tag;
         let ms = timed!(p);
         let ans = p.impact.len() + p.impact_taint.len() + p.upstream.len();
         let derived = p.reach.len() + ans;
         report(
            case,
            ms,
            ans,
            &format!(
               "impact={} taint={} upstream={} derived={}",
               p.impact.len(),
               p.impact_taint.len(),
               p.upstream.len(),
               derived
            ),
         );
      }
      "covering_xl_default" => {
         let inp = covering5_dataset();
         let mut p = Covering5Default::default();
         p.fact5 = inp.fact5;
         p.q0 = inp.q0;
         p.q01 = inp.q01;
         p.q012 = inp.q012;
         p.q0123 = inp.q0123;
         p.q1 = inp.q1;
         p.q12 = inp.q12;
         p.q123 = inp.q123;
         p.q2 = inp.q2;
         p.q23 = inp.q23;
         p.q234 = inp.q234;
         let ms = timed!(p);
         let ans = p.r0.len()
            + p.r01.len()
            + p.r012.len()
            + p.r0123.len()
            + p.r1.len()
            + p.r12.len()
            + p.r123.len()
            + p.r2.len()
            + p.r23.len()
            + p.r234.len();
         report(case, ms, ans, "phys_indices=11");
      }
      _ => {
         eprintln!("unknown case '{case}'");
         std::process::exit(2);
      }
   }
}
