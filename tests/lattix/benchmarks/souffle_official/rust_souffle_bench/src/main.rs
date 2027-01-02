//! 1:1 Rust Ascent ports of the official Soufflé benchmark suite matching
//! tests/ascent/benchmarks/souffle_official/programs/*.ascent verbatim.
//! Loads the exact same official tab-separated .facts files from disk, times
//! only prog.run(), and prints matching tuple counts.
//!
//! Usage: ascent_souffle_rust <case> <facts_dir>
#![allow(non_camel_case_types, clippy::all)]

use std::fs::File;
use std::io::{BufRead, BufReader};
use std::path::Path;
use std::str::FromStr;
use std::time::Instant;

use ascent::aggregators::max;
use ascent::{ascent, ascent_par};
use ascent_byods_rels::{trrel, trrel_uf};

// ============================================================================
// TSV .facts loaders (identical format to bench_souffle.cpp)
// ============================================================================

fn open_lines(path: &Path, optional: bool) -> Vec<String> {
   let file = match File::open(path) {
      Ok(f) => f,
      Err(e) => {
         if optional {
            return Vec::new();
         }
         eprintln!("ERROR: cannot open required facts file {}: {}", path.display(), e);
         std::process::exit(3);
      }
   };
   let reader = BufReader::new(file);
   reader
      .lines()
      .map(|l| l.expect("io error reading facts"))
      .filter(|l| !l.trim().is_empty())
      .collect()
}

fn parse_col<T: FromStr>(s: &str, path: &Path) -> T {
   s.trim().parse::<T>().unwrap_or_else(|_| {
      eprintln!("ERROR: malformed field '{}' in {}", s, path.display());
      std::process::exit(4);
   })
}

fn load1<T1: FromStr>(dir: &str, file: &str, opt: bool) -> Vec<(T1,)> {
   let p = Path::new(dir).join(file);
   open_lines(&p, opt).into_iter().map(|l| (parse_col(l.trim(), &p),)).collect()
}

fn load2<T1: FromStr, T2: FromStr>(dir: &str, file: &str, opt: bool) -> Vec<(T1, T2)> {
   let p = Path::new(dir).join(file);
   open_lines(&p, opt)
      .into_iter()
      .map(|l| {
         let mut it = l.split('\t');
         let a = parse_col(it.next().unwrap(), &p);
         let b = parse_col(it.next().unwrap(), &p);
         (a, b)
      })
      .collect()
}

fn load3<T1: FromStr, T2: FromStr, T3: FromStr>(dir: &str, file: &str, opt: bool) -> Vec<(T1, T2, T3)> {
   let p = Path::new(dir).join(file);
   open_lines(&p, opt)
      .into_iter()
      .map(|l| {
         let mut it = l.split('\t');
         let a = parse_col(it.next().unwrap(), &p);
         let b = parse_col(it.next().unwrap(), &p);
         let c = parse_col(it.next().unwrap(), &p);
         (a, b, c)
      })
      .collect()
}

fn load6<T: FromStr>(dir: &str, file: &str) -> Vec<(T, T, T, T, T, T)> {
   let p = Path::new(dir).join(file);
   open_lines(&p, false)
      .into_iter()
      .map(|l| {
         let mut it = l.split('\t');
         (
            parse_col(it.next().unwrap(), &p),
            parse_col(it.next().unwrap(), &p),
            parse_col(it.next().unwrap(), &p),
            parse_col(it.next().unwrap(), &p),
            parse_col(it.next().unwrap(), &p),
            parse_col(it.next().unwrap(), &p),
         )
      })
      .collect()
}

fn load7<T: FromStr>(dir: &str, file: &str) -> Vec<(T, T, T, T, T, T, T)> {
   let p = Path::new(dir).join(file);
   open_lines(&p, false)
      .into_iter()
      .map(|l| {
         let mut it = l.split('\t');
         (
            parse_col(it.next().unwrap(), &p),
            parse_col(it.next().unwrap(), &p),
            parse_col(it.next().unwrap(), &p),
            parse_col(it.next().unwrap(), &p),
            parse_col(it.next().unwrap(), &p),
            parse_col(it.next().unwrap(), &p),
            parse_col(it.next().unwrap(), &p),
         )
      })
      .collect()
}

fn report(case: &str, ms: f64, size: usize, extra: &str) {
   if extra.is_empty() {
      println!("RESULT impl=rust case={case} ms={ms:.3} size={size}");
   } else {
      println!("RESULT impl=rust case={case} ms={ms:.3} size={size} {extra}");
   }
}

macro_rules! timed {
   ($p:expr) => {{
      let t0 = Instant::now();
      $p.run();
      t0.elapsed().as_secs_f64() * 1000.0
   }};
}

// ============================================================================
// 1. pointsto (default, par, trrel_uf)
// ============================================================================

ascent! {
   struct PointsToDefault;
   relation assign_alloc(u32, u32);
   relation primitive_assign(u32, u32);
   relation load(u32, u32, u32);
   relation store(u32, u32, u32);
   relation assign(u32, u32);
   relation var_points_to(u32, u32);
   relation alias(u32, u32);

   assign(var1, var2) <-- primitive_assign(var1, var2);
   alias(iv1, iv2) <-- var_points_to(iv1, h), var_points_to(iv2, h);
   var_points_to(var, heap) <-- assign_alloc(var, heap);
   var_points_to(var1, heap) <-- assign(var2, var1), var_points_to(var2, heap);
   assign(var1, var2) <-- store(var1, iv2, f), alias(iv2, iv1), load(iv1, var2, f);
}

ascent_par! {
   struct PointsToPar;
   relation assign_alloc(u32, u32);
   relation primitive_assign(u32, u32);
   relation load(u32, u32, u32);
   relation store(u32, u32, u32);
   relation assign(u32, u32);
   relation var_points_to(u32, u32);
   relation alias(u32, u32);

   assign(var1, var2) <-- primitive_assign(var1, var2);
   alias(iv1, iv2) <-- var_points_to(iv1, h), var_points_to(iv2, h);
   var_points_to(var, heap) <-- assign_alloc(var, heap);
   var_points_to(var1, heap) <-- assign(var2, var1), var_points_to(var2, heap);
   assign(var1, var2) <-- store(var1, iv2, f), alias(iv2, iv1), load(iv1, var2, f);
}

ascent! {
   struct PointsToTrrelUf;
   relation assign_alloc(u32, u32);
   relation primitive_assign(u32, u32);
   relation load(u32, u32, u32);
   relation store(u32, u32, u32);
   relation assign(u32, u32);
   #[ds(trrel_uf)]
   relation assign_flow(u32, u32);
   relation var_points_to(u32, u32);
   relation alias(u32, u32);

   assign(var1, var2) <-- primitive_assign(var1, var2);
   assign_flow(var1, var2) <-- assign(var1, var2);
   alias(iv1, iv2) <-- var_points_to(iv1, h), var_points_to(iv2, h);
   var_points_to(var, heap) <-- assign_alloc(var, heap);
   var_points_to(var1, heap) <-- assign_flow(var2, var1), assign_alloc(var2, heap);
   assign(var1, var2) <-- store(var1, iv2, f), alias(iv2, iv1), load(iv1, var2, f);
}

// ============================================================================
// 2. components (default, par)
// ============================================================================

macro_rules! def_components {
   ($mac:ident, $name:ident) => {
      $mac! {
         struct $name;
         relation snet(u32, u32);
         relation train_in(u32, u32);
         relation ship_in(u32, u32);
         relation cap_in(u32, u32);

         relation sn_edge(u32, u32);
         relation sn_node(u32);
         relation sn_reachable(u32, u32);
         relation sn_roots(u32);
         relation sn_leafs(u32);
         relation sn_clique(u32, u32);

         sn_edge(x, y) <-- snet(x, y);
         sn_edge(1000000001u32, 1000000002u32);
         sn_edge(1000000003u32, 1000000001u32);
         sn_node(x) <-- sn_edge(x, _);
         sn_node(x) <-- sn_edge(_, x);
         sn_reachable(x, y) <-- sn_edge(x, y);
         sn_reachable(x, z) <-- sn_reachable(x, y), sn_reachable(y, z);
         sn_roots(x) <-- sn_node(x), !sn_edge(_, x);
         sn_leafs(x) <-- sn_node(x), !sn_edge(x, _);
         sn_clique(x, y) <-- sn_reachable(x, y), sn_reachable(y, x);

         relation eq_edge(u32, u32);
         relation eq_node(u32);
         relation eq_reachable(u32, u32);
         relation eq_roots(u32);
         relation eq_leafs(u32);
         relation eq_clique(u32, u32);

         eq_edge(5u32, 1000000004u32);
         eq_edge(5u32, 1000000005u32);
         eq_edge(x, y) <-- eq_edge(y, x);
         eq_node(x) <-- eq_edge(x, _);
         eq_node(x) <-- eq_edge(_, x);
         eq_reachable(x, y) <-- eq_edge(x, y);
         eq_reachable(x, z) <-- eq_reachable(x, y), eq_reachable(y, z);
         eq_roots(x) <-- eq_node(x), !eq_edge(_, x);
         eq_leafs(x) <-- eq_node(x), !eq_edge(x, _);
         eq_clique(x, y) <-- eq_reachable(x, y), eq_reachable(y, x);

         relation tr_edge(u32, u32);
         relation tr_node(u32);
         relation tr_reachable(u32, u32);
         relation tr_roots(u32);
         relation tr_leafs(u32);
         relation tr_clique(u32, u32);

         tr_edge(1000000006u32, 1000000007u32);
         tr_edge(x, y) <-- train_in(x, y);
         tr_node(x) <-- tr_edge(x, _);
         tr_node(x) <-- tr_edge(_, x);
         tr_reachable(x, y) <-- tr_edge(x, y);
         tr_reachable(x, z) <-- tr_reachable(x, y), tr_reachable(y, z);
         tr_roots(x) <-- tr_node(x), !tr_edge(_, x);
         tr_leafs(x) <-- tr_node(x), !tr_edge(x, _);
         tr_clique(x, y) <-- tr_reachable(x, y), tr_reachable(y, x);

         relation sh_edge(u32, u32);
         relation sh_node(u32);
         relation sh_reachable(u32, u32);
         relation sh_roots(u32);
         relation sh_leafs(u32);
         relation sh_clique(u32, u32);

         sh_edge(1000000007u32, 1000000008u32);
         sh_edge(x, y) <-- ship_in(x, y);
         sh_node(x) <-- sh_edge(x, _);
         sh_node(x) <-- sh_edge(_, x);
         sh_reachable(x, y) <-- sh_edge(x, y);
         sh_reachable(x, z) <-- sh_reachable(x, y), sh_reachable(y, z);
         sh_roots(x) <-- sh_node(x), !sh_edge(_, x);
         sh_leafs(x) <-- sh_node(x), !sh_edge(x, _);
         sh_clique(x, y) <-- sh_reachable(x, y), sh_reachable(y, x);

         relation cp_edge(u32, u32);
         relation cp_node(u32);
         relation cp_reachable(u32, u32);
         relation cp_roots(u32);
         relation cp_leafs(u32);
         relation cp_clique(u32, u32);

         cp_edge(1000000008u32, 1000000009u32);
         cp_edge(x, y) <-- cap_in(x, y);
         cp_node(x) <-- cp_edge(x, _);
         cp_node(x) <-- cp_edge(_, x);
         cp_reachable(x, y) <-- cp_edge(x, y);
         cp_reachable(x, z) <-- cp_reachable(x, y), cp_reachable(y, z);
         cp_roots(x) <-- cp_node(x), !cp_edge(_, x);
         cp_leafs(x) <-- cp_node(x), !cp_edge(x, _);
         cp_clique(x, y) <-- cp_reachable(x, y), cp_reachable(y, x);

         relation lon_reachable(u32, u32);
         lon_reachable(x, y) <-- tr_reachable(x, y);
         lon_reachable(x, y) <-- sh_reachable(x, y);
         lon_reachable(x, y) <-- cp_reachable(x, y);
         lon_reachable(x, z) <-- lon_reachable(x, y), lon_reachable(y, z);

         relation result(u32);
         result(1u32) <-- sn_reachable(1000000003u32, 1000000002u32);
         result(2u32) <-- !sn_reachable(1000000002u32, 1000000003u32);
         result(3u32) <-- eq_reachable(1000000005u32, 1000000004u32);
         result(4u32) <-- eq_reachable(1000000004u32, 1000000005u32);
         result(5u32) <-- lon_reachable(1000000006u32, 1000000009u32);
      }
   };
}
def_components!(ascent, ComponentsDefault);
def_components!(ascent_par, ComponentsPar);

// ============================================================================
// 3. topological_ordering (default, par)
// ============================================================================

macro_rules! def_topo {
   ($mac:ident, $name:ident) => {
      $mac! {
         struct $name;
         relation edge(i32, i32);
         relation vertex(i32);
         relation is_before(i32, i32);
         relation is_after(i32, i32);
         relation indices(i32, i32);
         relation index(i32, i32);

         vertex(v) <-- edge(v, _);
         vertex(v) <-- edge(_, v);

         is_before(x, y) <-- edge(x, y);
         is_before(x, y) <-- is_before(x, z), is_before(z, y);

         is_after(x, y) <-- edge(y, x);
         is_after(x, y) <-- is_after(z, x), is_after(y, z);

         indices(x, 0) <-- vertex(x), !edge(_, x), !edge(x, _);
         indices(x, 1) <-- vertex(x), !edge(_, x), edge(x, _);

         indices(x, i + 1) <--
            is_before(y, x),
            !is_before(x, y),
            is_after(x, y),
            indices(y, i);

         index(x, i) <-- indices(x, i), !indices(x, i + 1);
      }
   };
}
def_topo!(ascent, TopoDefault);
def_topo!(ascent_par, TopoPar);

// ============================================================================
// 4. access-policy (default, par)
// ============================================================================

macro_rules! def_access_policy {
   ($mac:ident, $name:ident) => {
      $mac! {
         struct $name;
         relation view_employee(i32, i32, i32, i32, i32, i32, i32, i32);
         relation view_cw_priv(i32, i32, i32, i32);
         relation view_bank1(i32, i32, i32);
         relation view_bank2(i32, i32, i32);

         relation employee(i32, i32, i32, i32, i32, i32, i32);
         relation inslogtable(i32, i32, i32);
         relation insurance(i32);
         relation bank1(i32, i32);
         relation bank2(i32, i32);
         relation inscw_priv(i32, i32, i32);
         relation delcw_priv(i32, i32, i32);
         relation cw_priv(i32, i32, i32);

         view_employee(4, person, ssn, salary, email, dept, pos, bday) <--
            employee(person, ssn, salary, email, dept, pos, bday);

         view_employee(person, person, ssn, salary, email, dept, pos, bday) <--
            view_employee(4, person, ssn, salary, email, dept, pos, bday);

         view_employee(user, person, ssn, salary, email, dept, pos, bday) <--
            view_employee(4, user, _, _, _, dept, 3, _),
            view_employee(4, person, ssn, salary, email, dept, pos, bday);

         view_employee(user, person, 0, 0, email, dept, pos, bday) <--
            view_employee(4, user, _, _, _, _, _, _),
            view_employee(4, person, _, _, email, dept, pos, bday);

         view_employee(user, person, 0, 0, 0, 0, 0, bday) <--
            insurance(user),
            view_employee(4, person, _, _, _, _, _, bday),
            inslogtable(user, person, 92311);

         view_cw_priv(2, person, b1, b2) <-- cw_priv(person, b1, b2);
         view_bank1(2, d1, d2) <-- bank1(d1, d2);
         view_bank1(user, d1, d2) <--
            view_cw_priv(2, user, 1, _),
            delcw_priv(user, 1, _),
            inscw_priv(user, 1, 0),
            view_bank1(2, d1, d2);
         view_bank2(2, d1, d2) <-- bank2(d1, d2);
         view_bank2(user, d1, d2) <--
            view_cw_priv(2, user, _, 1),
            delcw_priv(user, _, 1),
            inscw_priv(user, 0, 1),
            view_bank2(2, d1, d2);
      }
   };
}
def_access_policy!(ascent, AccessPolicyDefault);
def_access_policy!(ascent_par, AccessPolicyPar);

// ============================================================================
// 5. nfsa2fsa (default, par)
// ============================================================================

const K_BIT_NIL: u32 = 1u32;
#[inline]
fn bcons(h: i32, t: u32) -> u32 { (t << 1) | ((h as u32) & 1) }
#[inline]
fn btail(x: u32) -> u32 { x >> 1 }

const K_WORD_NIL: u64 = 0u64;
#[inline]
fn wcons(h: i32, t: u64) -> u64 {
   let len = (t >> 56) + 1;
   let payload = ((t & 0x00FF_FFFF_FFFF_FFFFu64) << 8) | ((h as u64) & 0xFFu64);
   (len << 56) | payload
}
#[inline]
fn wtail(w: u64) -> u64 {
   let len = (w >> 56) - 1;
   let payload = (w & 0x00FF_FFFF_FFFF_FFFFu64) >> 8;
   (len << 56) | payload
}

macro_rules! def_nfsa2fsa {
   ($mac:ident, $name:ident) => {
      $mac! {
         struct $name;
         relation tr(i32, i32, i32);

         relation state(i32);
         state(x) <-- tr(x, _, _);
         state(x) <-- tr(_, x, _);

         relation alphabet(i32);
         alphabet(x) <-- tr(_, _, x);

         relation nfsa_state(i32);
         relation nfsa_start_state(i32);
         relation nfsa_final(i32);
         relation nfsa_alphabet(i32);
         relation nfsa_tr(i32, i32, i32);
         relation nfsa_max_acc(i32);

         nfsa_start_state(1);
         nfsa_state(s) <-- state(s);
         nfsa_final(fs) <-- agg fs = max(s) in state(s);
         nfsa_alphabet(c) <-- alphabet(c);
         nfsa_max_acc(5);
         nfsa_tr(s, q, c) <-- tr(s, q, c);

         relation nw_len(u64, i32);
         relation nw_sublist(u64);
         nw_len(K_WORD_NIL, 0);
         nw_len(w, l + 1) <-- nw_sublist(w), if *w != K_WORD_NIL, nw_len(wtail(*w), l);
         nw_sublist(K_WORD_NIL);
         nw_sublist(wcons(*h, *t)) <--
            nfsa_alphabet(h), nw_sublist(t), nw_len(t, l), nfsa_max_acc(max_size), if l < max_size;

         relation nfsa_accepts_from(u64, i32);
         relation nfsa_accepts(u64);
         nfsa_accepts_from(K_WORD_NIL, s) <-- nfsa_final(s);
         nfsa_accepts_from(wcons(*h, *t), s) <--
            nfsa_alphabet(h), nfsa_state(s), nw_sublist(t),
            nfsa_tr(s, q, h), nfsa_accepts_from(t, q);
         nfsa_accepts(w) <-- nw_sublist(w), nfsa_start_state(s), nfsa_accepts_from(w, s);

         relation fs_size(i32);
         relation fs_element(i32);
         relation fs_len(u32, i32);
         relation fs_sublist(u32);
         relation fs_vector(u32);
         relation fs_member_at(u32, i32, i32);

         fs_size(sz) <-- nfsa_final(sz);
         fs_element(0);
         fs_element(1);

         fs_len(K_BIT_NIL, 0);
         fs_len(x, l + 1) <-- fs_sublist(x), if *x > K_BIT_NIL, fs_len(btail(*x), l);
         fs_sublist(K_BIT_NIL);
         fs_sublist(bcons(*h, *t)) <--
            fs_element(h), fs_sublist(t), fs_len(t, l), fs_size(max_size), if l < max_size;
         fs_vector(list) <-- fs_sublist(list), fs_size(max_size), fs_len(list, max_size);

         fs_member_at(bcons(*h, *t), idx, member) <--
            fs_element(h), fs_sublist(t), fs_element(member),
            fs_member_at(t, idx, member);
         fs_member_at(ht, idx, member) <--
            fs_element(h), fs_sublist(t), fs_element(member),
            fs_size(max_size), if h == member,
            let ht = bcons(*h, *t),
            fs_len(ht, idx), if idx <= max_size;

         relation not_fsa_start_state(u32);
         not_fsa_start_state(s) <-- fs_member_at(s, x, 1), !nfsa_start_state(x);

         relation has_x(u32, i32, i32);
         has_x(s, y, a) <-- fs_member_at(s, x, 1), nfsa_tr(x, y, a);

         relation not_fsa_tr(u32, u32, i32);
         not_fsa_tr(s, q, a) <--
            fs_vector(s), fs_vector(q), nfsa_alphabet(a),
            nfsa_tr(x, y, a), fs_member_at(s, x, 1), !fs_member_at(q, y, 1);
         not_fsa_tr(s, q, a) <--
            fs_vector(s), fs_vector(q), nfsa_alphabet(a),
            fs_member_at(q, y, 1), !has_x(s, y, a);

         relation fsa_state(u32);
         relation fsa_start_state(u32);
         relation fsa_final(u32);
         relation fsa_alphabet(i32);
         relation fsa_tr_rel(u32, u32, i32);
         relation fsa_max_acc(i32);

         fsa_state(s) <-- fs_vector(s);
         fsa_start_state(s) <-- fs_member_at(s, init, 1), nfsa_start_state(init), !not_fsa_start_state(s);
         fsa_final(s) <-- nfsa_final(fin), fs_member_at(s, fin, 1);
         fsa_alphabet(c) <-- alphabet(c);
         fsa_max_acc(5);

         fsa_tr_rel(s, q, a) <--
            fs_vector(s), fs_vector(q), nfsa_alphabet(a),
            !not_fsa_tr(s, q, a),
            nfsa_tr(x, y, a),
            fs_member_at(s, x, 1), fs_member_at(q, y, 1);

         relation fw_len(u64, i32);
         relation fw_sublist(u64);
         fw_len(K_WORD_NIL, 0);
         fw_len(w, l + 1) <-- fw_sublist(w), if *w != K_WORD_NIL, fw_len(wtail(*w), l);
         fw_sublist(K_WORD_NIL);
         fw_sublist(wcons(*h, *t)) <--
            fsa_alphabet(h), fw_sublist(t), fw_len(t, l), fsa_max_acc(max_size), if l < max_size;

         relation fsa_accepts_from(u64, u32);
         relation fsa_accepts(u64);
         fsa_accepts_from(K_WORD_NIL, s) <-- fsa_final(s);
         fsa_accepts_from(wcons(*h, *t), s) <--
            fsa_alphabet(h), fsa_state(s), fw_sublist(t),
            fsa_tr_rel(s, q, h), fsa_accepts_from(t, q);
         fsa_accepts(w) <-- fw_sublist(w), fsa_start_state(s), fsa_accepts_from(w, s);

         relation fsa_state_to_str(u32, String);
         fsa_state_to_str(K_BIT_NIL, String::from(" "));
         fsa_state_to_str(bcons(0, *t), format!("0{}", s)) <-- fs_sublist(t), fsa_state_to_str(t, s);
         fsa_state_to_str(bcons(1, *t), format!("1{}", s)) <-- fs_sublist(t), fsa_state_to_str(t, s);

         relation word_to_str(u64, String);
         word_to_str(K_WORD_NIL, String::from(" "));
         word_to_str(wcons(*h, *t), format!("{}{}", h, s)) <--
            fsa_alphabet(h), fw_sublist(t), word_to_str(t, s);

         relation fsa_accepted(String);
         fsa_accepted(w.clone()) <-- fsa_accepts(list), word_to_str(list, w);

         relation nfsa_accepted(String);
         nfsa_accepted(w.clone()) <-- nfsa_accepts(list), word_to_str(list, w);

         relation fsa_tr(String, String, i32);
         fsa_tr(s_str.clone(), q_str.clone(), c) <--
            fsa_tr_rel(s, q, c), fsa_state_to_str(s, s_str), fsa_state_to_str(q, q_str);
      }
   };
}
def_nfsa2fsa!(ascent, Nfsa2FsaDefault);
def_nfsa2fsa!(ascent_par, Nfsa2FsaPar);

// ============================================================================
// 6 & 7. cprog4 & cprog5 (default, par)
// ============================================================================

macro_rules! def_cprog4 {
   ($mac:ident, $name:ident) => {
      $mac! {
         struct $name;
         relation low(i32);
         relation med(i32);
         relation high(i32);
         relation loop_st(i32, i32, i32, i32);
         relation r_out(u8);

         loop_st(0, 0, 0, 0);
         loop_st(1, h, y, z) <-- loop_st(0, _, y, z), high(h);
         loop_st(2, x, y, m) <-- loop_st(1, x, y, _), med(m);
         loop_st(3, x, l, z) <-- loop_st(0, _, _, z), loop_st(1, x, _, _), low(l);
         loop_st(7, x, y, z) <-- loop_st(3, x, y, z), if x <= z, if z <= y;

         loop_st(4, x, y, z) <-- loop_st(3, x, y, z), if x > z;
         loop_st(4, x, y, z) <-- loop_st(3, x, y, z), if z > y;

         loop_st(5, x, y, z + 1) <-- loop_st(4, x, y, z), if x > z;
         loop_st(5, x, y + 1, z) <-- loop_st(4, x, y, z), if z > y, if z <= z;

         loop_st(3, x, y, z) <-- loop_st(5, x, y, z);

         r_out(1u8) <-- loop_st(7, x, y, z), if x == z, if y == z;
      }
   };
}
def_cprog4!(ascent, Cprog4Default);
def_cprog4!(ascent_par, Cprog4Par);

macro_rules! def_cprog5 {
   ($mac:ident, $name:ident) => {
      $mac! {
         struct $name;
         relation low(i32);
         relation med(i32);
         relation high(i32);
         relation loop_st(i32, i32, i32, i32);
         relation r_out(u8);

         loop_st(0, 0, 0, 0);
         loop_st(1, h, y, z) <-- loop_st(0, _, y, z), high(h);
         loop_st(2, x, y, m) <-- loop_st(1, x, y, _), med(m);
         loop_st(3, x, l, z) <-- loop_st(0, _, _, z), loop_st(1, x, _, _), low(l);

         loop_st(7, x, y, z) <-- loop_st(3, x, y, z), if x <= y;
         loop_st(4, x, 0, z) <-- loop_st(3, x, y, z), if x > y;
         loop_st(4, x, y + 1, z) <-- loop_st(4, x, y, z), if z > y;
         loop_st(3, x, y, z + 1) <-- loop_st(4, x, y, z), if z <= y;

         r_out(1u8) <-- loop_st(7, x, _, z), if x == z;
      }
   };
}
def_cprog5!(ascent, Cprog5Default);
def_cprog5!(ascent_par, Cprog5Par);

// ============================================================================
// 8. orbits (default, par)
// ============================================================================

macro_rules! def_orbits {
   ($mac:ident, $name:ident) => {
      $mac! {
         struct $name;
         relation orbits_in(u32, u32);
         relation orbits(u32, u32);
         relation intermediate(u32, u32);
         relation satellite(u32, u32);

         orbits(x, y) <-- orbits_in(x, y);
         orbits(x, y) <-- orbits(x, z), orbits(z, y);
         intermediate(x, y) <-- orbits(x, z), orbits(z, y);
         satellite(x, y) <-- orbits(x, y), !intermediate(x, y);
      }
   };
}
def_orbits!(ascent, OrbitsDefault);
def_orbits!(ascent_par, OrbitsPar);

// ============================================================================
// 9 & 10. po1 & po5 (default, par)
// ============================================================================

macro_rules! def_po1 {
   ($mac:ident, $name:ident) => {
      $mac! {
         struct $name;
         relation check(u32, u32, u32, u32, u32, u32);
         relation in_rel(u32, u32, u32, u32, u32, u32, u32);
         relation a_out(u32, u32);

         a_out(1u32, i)  <-- check(_, b, c, d, e, f), in_rel(_, b, c, d, e, f, i);
         a_out(2u32, i)  <-- check(a, _, c, d, e, f), in_rel(a, _, c, d, e, f, i);
         a_out(3u32, i)  <-- check(a, b, _, d, e, f), in_rel(a, b, _, d, e, f, i);
         a_out(4u32, i)  <-- check(a, b, c, _, e, f), in_rel(a, b, c, _, e, f, i);
         a_out(5u32, i)  <-- check(a, b, c, d, _, f), in_rel(a, b, c, d, _, f, i);
         a_out(6u32, i)  <-- check(a, b, c, d, e, _), in_rel(a, b, c, d, e, _, i);
         a_out(7u32, i)  <-- check(_, _, c, d, e, f), in_rel(_, _, c, d, e, f, i);
         a_out(8u32, i)  <-- check(a, _, _, d, e, f), in_rel(a, _, _, d, e, f, i);
         a_out(9u32, i)  <-- check(a, b, _, _, e, f), in_rel(a, b, _, _, e, f, i);
         a_out(10u32, i) <-- check(a, b, c, _, _, f), in_rel(a, b, c, _, _, f, i);
         a_out(11u32, i) <-- check(a, b, c, d, _, _), in_rel(a, b, c, d, _, _, i);
         a_out(12u32, i) <-- check(_, _, _, d, e, f), in_rel(_, _, _, d, e, f, i);
         a_out(13u32, i) <-- check(a, _, _, _, e, f), in_rel(a, _, _, _, e, f, i);
         a_out(14u32, i) <-- check(a, b, _, _, _, f), in_rel(a, b, _, _, _, f, i);
         a_out(15u32, i) <-- check(a, b, c, _, _, _), in_rel(a, b, c, _, _, _, i);
         a_out(16u32, i) <-- check(_, _, _, _, e, f), in_rel(_, _, _, _, e, f, i);
         a_out(17u32, i) <-- check(a, _, _, _, _, f), in_rel(a, _, _, _, _, f, i);
         a_out(18u32, i) <-- check(a, b, _, _, _, _), in_rel(a, b, _, _, _, _, i);
         a_out(19u32, i) <-- check(a, b, c, d, e, f), in_rel(a, b, c, d, e, f, i);
      }
   };
}
def_po1!(ascent, Po1Default);
def_po1!(ascent_par, Po1Par);

macro_rules! def_po5 {
   ($mac:ident, $name:ident) => {
      $mac! {
         struct $name;
         relation check(u32, u32, u32, u32, u32, u32);
         relation in_rel(u32, u32, u32, u32, u32, u32, u32);
         relation a_out(u32, u32);

         a_out(1u32, i)  <-- check(a, b, c, d, e, f), in_rel(a, b, c, d, e, f, i);
         a_out(2u32, i)  <-- check(a, _, _, d, e, f), in_rel(a, _, _, d, e, f, i);
         a_out(3u32, i)  <-- check(a, b, _, d, e, f), in_rel(a, b, _, d, e, f, i);
         a_out(4u32, i)  <-- check(a, _, _, _, e, f), in_rel(a, _, _, _, e, f, i);
         a_out(5u32, i)  <-- check(a, b, _, _, _, f), in_rel(a, b, _, _, _, f, i);
         a_out(6u32, i)  <-- check(a, _, _, _, _, _), in_rel(a, _, _, _, _, _, i);
         a_out(7u32, i)  <-- check(a, b, _, d, e, f), in_rel(a, b, _, d, e, f, i);
         a_out(8u32, i)  <-- check(a, b, _, _, e, f), in_rel(a, b, _, _, e, f, i);
         a_out(9u32, i)  <-- check(a, b, _, _, _, f), in_rel(a, b, _, _, _, f, i);
         a_out(10u32, i) <-- check(a, b, _, _, _, _), in_rel(a, b, _, _, _, _, i);
         a_out(11u32, i) <-- check(a, b, c, _, e, f), in_rel(a, b, c, _, e, f, i);
         a_out(12u32, i) <-- check(a, _, c, _, _, f), in_rel(a, _, c, _, _, f, i);
         a_out(13u32, i) <-- check(a, b, c, _, _, _), in_rel(a, b, c, _, _, _, i);
         a_out(14u32, i) <-- check(a, b, c, d, _, f), in_rel(a, b, c, d, _, f, i);
         a_out(15u32, i) <-- check(a, _, c, d, _, _), in_rel(a, _, c, d, _, _, i);
      }
   };
}
def_po5!(ascent, Po5Default);
def_po5!(ascent_par, Po5Par);

// ============================================================================
// 11. tak (default, par)
// ============================================================================

macro_rules! def_tak {
   ($mac:ident, $name:ident) => {
      $mac! {
         struct $name;
         relation low1(i32);
         relation low2(i32);
         relation high1(i32);
         relation high2(i32);
         relation natural(i32);
         relation tak(i32, i32, i32, i32, u64);
         relation tak_query(i32, u64);

         natural(x) <-- low1(x);
         natural(n + 1) <-- natural(n), high1(h), if n < h;

         tak(x, y, z, y, 0u64) <-- natural(x), natural(y), natural(z), if y >= x;

         tak(x, y, z, v, q1.wrapping_add(*q2).wrapping_add(*q3).wrapping_add(*q4).wrapping_add(1u64)) <--
            tak(xm1, y, z, v1, q1),
            let x = xm1 + 1,
            if *y < x,
            tak(y - 1, z, x, v2, q2),
            tak(z - 1, x, y, v3, q3),
            tak(v1, v2, v3, v, q4);

         tak_query(n, q) <--
            tak(n, 0, np1, _, q),
            if *np1 == n + 1,
            low2(l), high2(h),
            if n >= l, if n < h;
      }
   };
}
def_tak!(ascent, TakDefault);
def_tak!(ascent_par, TakPar);

// ============================================================================
// 12 & 13. tc & trans (default, par, trrel, trrel_uf)
// ============================================================================

macro_rules! def_tc_full {
   ($mac:ident, $name:ident) => {
      $mac! {
         struct $name;
         relation base(u32, u32);
         relation tcl(u32, u32);
         relation tcr(u32, u32);
         relation tc(u32, u32);

         tcl(x, y) <-- base(x, y);
         tcl(x, y) <-- tcl(x, z), base(z, y);

         tcr(x, y) <-- base(x, y);
         tcr(x, y) <-- base(x, z), tcr(z, y);

         tc(x, y) <-- base(x, y);
         tc(x, y) <-- tc(x, z), tc(z, y);
      }
   };
}
def_tc_full!(ascent, TcFullDefault);
def_tc_full!(ascent_par, TcFullPar);

macro_rules! def_tc_single {
   ($mac:ident, $name:ident) => {
      $mac! {
         struct $name;
         relation base(u32, u32);
         relation tc(u32, u32);
         tc(x, y) <-- base(x, y);
         tc(x, y) <-- tc(x, z), base(z, y);
      }
   };
}
def_tc_single!(ascent, TcSingleDefault);
def_tc_single!(ascent_par, TcSinglePar);

ascent! {
   struct TcSingleTrrel;
   relation base(u32, u32);
   #[ds(trrel)]
   relation tc(u32, u32);
   tc(x, y) <-- base(x, y);
}

ascent! {
   struct TcSingleTrrelUf;
   relation base(u32, u32);
   #[ds(trrel_uf)]
   relation tc(u32, u32);
   tc(x, y) <-- base(x, y);
}

macro_rules! def_trans {
   ($mac:ident, $name:ident) => {
      $mac! {
         struct $name;
         relation a_in(u32, u32);
         relation a(u32, u32);
         a(x, y) <-- a_in(x, y);
         a(x, z) <-- a(x, y), a(y, z);
      }
   };
}
def_trans!(ascent, TransDefault);
def_trans!(ascent_par, TransPar);

ascent! {
   struct TransTrrel;
   relation a_in(u32, u32);
   #[ds(trrel)]
   relation a(u32, u32);
   a(x, y) <-- a_in(x, y);
}

ascent! {
   struct TransTrrelUf;
   relation a_in(u32, u32);
   #[ds(trrel_uf)]
   relation a(u32, u32);
   a(x, y) <-- a_in(x, y);
}

// ============================================================================
// Main dispatcher
// ============================================================================

fn main() {
   let args: Vec<String> = std::env::args().collect();
   if args.len() < 3 {
      eprintln!("Usage: {} <case> <facts_dir>", args[0]);
      std::process::exit(2);
   }
   let case = args[1].as_str();
   let dir = args[2].as_str();

   match case {
      "pointsto_default" => {
         let mut p = PointsToDefault::default();
         p.assign_alloc = load2(dir, "AssignAlloc.facts", false);
         p.primitive_assign = load2(dir, "PrimitiveAssign.facts", false);
         p.load = load3(dir, "Load.facts", false);
         p.store = load3(dir, "Store.facts", false);
         let ms = timed!(p);
         let (a, al, v) = (p.assign.len(), p.alias.len(), p.var_points_to.len());
         report(case, ms, a + al + v, &format!("assign={a} alias={al} vpt={v}"));
      }
      "pointsto_par" => {
         let mut p = PointsToPar::default();
         p.assign_alloc = load2(dir, "AssignAlloc.facts", false).into_iter().collect();
         p.primitive_assign = load2(dir, "PrimitiveAssign.facts", false).into_iter().collect();
         p.load = load3(dir, "Load.facts", false).into_iter().collect();
         p.store = load3(dir, "Store.facts", false).into_iter().collect();
         let ms = timed!(p);
         let (a, al, v) = (p.assign.len(), p.alias.len(), p.var_points_to.len());
         report(case, ms, a + al + v, &format!("assign={a} alias={al} vpt={v}"));
      }
      "pointsto_trrel_uf" => {
         let mut p = PointsToTrrelUf::default();
         p.assign_alloc = load2(dir, "AssignAlloc.facts", false);
         p.primitive_assign = load2(dir, "PrimitiveAssign.facts", false);
         p.load = load3(dir, "Load.facts", false);
         p.store = load3(dir, "Store.facts", false);
         let ms = timed!(p);
         let (a, al, v) = (p.assign.len(), p.alias.len(), p.var_points_to.len());
         report(case, ms, a + al + v, &format!("assign={a} alias={al} vpt={v}"));
      }
      "components_default" => {
         let mut p = ComponentsDefault::default();
         p.snet = load2(dir, "SNet.facts", false);
         p.train_in = load2(dir, "Train.facts", false);
         p.ship_in = load2(dir, "Ship.facts", false);
         p.cap_in = load2(dir, "Cap.facts", false);
         let ms = timed!(p);
         let res_sz = p.result.len();
         let reach = p.sn_reachable.len()
            + p.eq_reachable.len()
            + p.tr_reachable.len()
            + p.sh_reachable.len()
            + p.cp_reachable.len()
            + p.lon_reachable.len();
         let clique = p.sn_clique.len()
            + p.eq_clique.len()
            + p.tr_clique.len()
            + p.sh_clique.len()
            + p.cp_clique.len();
         let rl = p.sn_roots.len()
            + p.sn_leafs.len()
            + p.tr_roots.len()
            + p.tr_leafs.len()
            + p.sh_roots.len()
            + p.sh_leafs.len()
            + p.cp_roots.len()
            + p.cp_leafs.len();
         report(case, ms, reach + clique + rl + res_sz, &format!("result={res_sz} reach={reach} clique={clique} rl={rl}"));
      }
      "components_par" => {
         let mut p = ComponentsPar::default();
         p.snet = load2(dir, "SNet.facts", false).into_iter().collect();
         p.train_in = load2(dir, "Train.facts", false).into_iter().collect();
         p.ship_in = load2(dir, "Ship.facts", false).into_iter().collect();
         p.cap_in = load2(dir, "Cap.facts", false).into_iter().collect();
         let ms = timed!(p);
         let res_sz = p.result.len();
         let reach = p.sn_reachable.len()
            + p.eq_reachable.len()
            + p.tr_reachable.len()
            + p.sh_reachable.len()
            + p.cp_reachable.len()
            + p.lon_reachable.len();
         let clique = p.sn_clique.len()
            + p.eq_clique.len()
            + p.tr_clique.len()
            + p.sh_clique.len()
            + p.cp_clique.len();
         let rl = p.sn_roots.len()
            + p.sn_leafs.len()
            + p.tr_roots.len()
            + p.tr_leafs.len()
            + p.sh_roots.len()
            + p.sh_leafs.len()
            + p.cp_roots.len()
            + p.cp_leafs.len();
         report(case, ms, reach + clique + rl + res_sz, &format!("result={res_sz} reach={reach} clique={clique} rl={rl}"));
      }
      "topological_ordering_default" => {
         let mut p = TopoDefault::default();
         p.edge = load2(dir, "edge.facts", false);
         let ms = timed!(p);
         let (ib, ia, idxs, idx) = (p.is_before.len(), p.is_after.len(), p.indices.len(), p.index.len());
         report(case, ms, ib + ia + idxs + idx, &format!("before={ib} after={ia} indices={idxs} index={idx}"));
      }
      "topological_ordering_par" => {
         let mut p = TopoPar::default();
         p.edge = load2(dir, "edge.facts", false).into_iter().collect();
         let ms = timed!(p);
         let (ib, ia, idxs, idx) = (p.is_before.len(), p.is_after.len(), p.indices.len(), p.index.len());
         report(case, ms, ib + ia + idxs + idx, &format!("before={ib} after={ia} indices={idxs} index={idx}"));
      }
      "access_policy_default" => {
         let mut p = AccessPolicyDefault::default();
         p.employee = load7(dir, "employee.facts");
         p.inslogtable = load3(dir, "inslogtable.facts", false);
         p.insurance = load1(dir, "insurance.facts", false);
         p.bank1 = load2(dir, "bank1.facts", true);
         p.bank2 = load2(dir, "bank2.facts", true);
         p.cw_priv = load3(dir, "cwPriv.facts", true);
         p.inscw_priv = load3(dir, "inscwPriv.facts", true);
         p.delcw_priv = load3(dir, "delcwPriv.facts", true);
         let ms = timed!(p);
         let ve = p.view_employee.len();
         report(case, ms, ve, &format!("view_employee={ve}"));
      }
      "access_policy_par" => {
         let mut p = AccessPolicyPar::default();
         p.employee = load7(dir, "employee.facts").into_iter().collect();
         p.inslogtable = load3(dir, "inslogtable.facts", false).into_iter().collect();
         p.insurance = load1(dir, "insurance.facts", false).into_iter().collect();
         p.bank1 = load2(dir, "bank1.facts", true).into_iter().collect();
         p.bank2 = load2(dir, "bank2.facts", true).into_iter().collect();
         p.cw_priv = load3(dir, "cwPriv.facts", true).into_iter().collect();
         p.inscw_priv = load3(dir, "inscwPriv.facts", true).into_iter().collect();
         p.delcw_priv = load3(dir, "delcwPriv.facts", true).into_iter().collect();
         let ms = timed!(p);
         let ve = p.view_employee.len();
         report(case, ms, ve, &format!("view_employee={ve}"));
      }
      "nfsa2fsa_default" => {
         let mut p = Nfsa2FsaDefault::default();
         p.tr = load3(dir, "tr.facts", false);
         let ms = timed!(p);
         let (ft, fa, na, nft) = (p.fsa_tr.len(), p.fsa_accepted.len(), p.nfsa_accepted.len(), p.not_fsa_tr.len());
         report(case, ms, ft + fa + na, &format!("fsa_tr={ft} fsa_acc={fa} nfsa_acc={na} not_fsa_tr={nft}"));
      }
      "nfsa2fsa_par" => {
         let mut p = Nfsa2FsaPar::default();
         p.tr = load3(dir, "tr.facts", false).into_iter().collect();
         let ms = timed!(p);
         let (ft, fa, na, nft) = (p.fsa_tr.len(), p.fsa_accepted.len(), p.nfsa_accepted.len(), p.not_fsa_tr.len());
         report(case, ms, ft + fa + na, &format!("fsa_tr={ft} fsa_acc={fa} nfsa_acc={na} not_fsa_tr={nft}"));
      }
      "cprog4_default" => {
         let mut p = Cprog4Default::default();
         p.low = load1(dir, "low.facts", false);
         p.med = load1(dir, "med.facts", false);
         p.high = load1(dir, "high.facts", false);
         let ms = timed!(p);
         report(case, ms, p.loop_st.len(), &format!("R={}", p.r_out.len()));
      }
      "cprog4_par" => {
         let mut p = Cprog4Par::default();
         p.low = load1(dir, "low.facts", false).into_iter().collect();
         p.med = load1(dir, "med.facts", false).into_iter().collect();
         p.high = load1(dir, "high.facts", false).into_iter().collect();
         let ms = timed!(p);
         report(case, ms, p.loop_st.len(), &format!("R={}", p.r_out.len()));
      }
      "cprog5_default" => {
         let mut p = Cprog5Default::default();
         p.low = load1(dir, "low.facts", false);
         p.med = load1(dir, "med.facts", false);
         p.high = load1(dir, "high.facts", false);
         let ms = timed!(p);
         report(case, ms, p.loop_st.len(), &format!("R={}", p.r_out.len()));
      }
      "cprog5_par" => {
         let mut p = Cprog5Par::default();
         p.low = load1(dir, "low.facts", false).into_iter().collect();
         p.med = load1(dir, "med.facts", false).into_iter().collect();
         p.high = load1(dir, "high.facts", false).into_iter().collect();
         let ms = timed!(p);
         report(case, ms, p.loop_st.len(), &format!("R={}", p.r_out.len()));
      }
      "orbits_default" => {
         let mut p = OrbitsDefault::default();
         p.orbits_in = load2(dir, "orbits.facts", false);
         let ms = timed!(p);
         let (o, i, s) = (p.orbits.len(), p.intermediate.len(), p.satellite.len());
         report(case, ms, s, &format!("orbits={o} inter={i} sat={s}"));
      }
      "orbits_par" => {
         let mut p = OrbitsPar::default();
         p.orbits_in = load2(dir, "orbits.facts", false).into_iter().collect();
         let ms = timed!(p);
         let (o, i, s) = (p.orbits.len(), p.intermediate.len(), p.satellite.len());
         report(case, ms, s, &format!("orbits={o} inter={i} sat={s}"));
      }
      "po1_default" => {
         let mut p = Po1Default::default();
         p.check = load6(dir, "Check.facts");
         p.in_rel = load7(dir, "In.facts");
         let ms = timed!(p);
         report(case, ms, p.a_out.len(), "");
      }
      "po1_par" => {
         let mut p = Po1Par::default();
         p.check = load6(dir, "Check.facts").into_iter().collect();
         p.in_rel = load7(dir, "In.facts").into_iter().collect();
         let ms = timed!(p);
         report(case, ms, p.a_out.len(), "");
      }
      "po5_default" => {
         let mut p = Po5Default::default();
         p.check = load6(dir, "Check.facts");
         p.in_rel = load7(dir, "In.facts");
         let ms = timed!(p);
         report(case, ms, p.a_out.len(), "");
      }
      "po5_par" => {
         let mut p = Po5Par::default();
         p.check = load6(dir, "Check.facts").into_iter().collect();
         p.in_rel = load7(dir, "In.facts").into_iter().collect();
         let ms = timed!(p);
         report(case, ms, p.a_out.len(), "");
      }
      "tak_default" => {
         let mut p = TakDefault::default();
         p.low1 = load1(dir, "low1.facts", false);
         p.low2 = load1(dir, "low2.facts", false);
         p.high1 = load1(dir, "high1.facts", false);
         p.high2 = load1(dir, "high2.facts", false);
         let ms = timed!(p);
         let qsum: u64 = p.tak_query.iter().fold(0u64, |acc, (_, q)| acc.wrapping_add(*q));
         report(case, ms, p.tak.len(), &format!("query={} qsum={qsum}", p.tak_query.len()));
      }
      "tak_par" => {
         let mut p = TakPar::default();
         p.low1 = load1(dir, "low1.facts", false).into_iter().collect();
         p.low2 = load1(dir, "low2.facts", false).into_iter().collect();
         p.high1 = load1(dir, "high1.facts", false).into_iter().collect();
         p.high2 = load1(dir, "high2.facts", false).into_iter().collect();
         let ms = timed!(p);
         let qsum: u64 = p.tak_query.iter().fold(0u64, |acc, (_, q)| acc.wrapping_add(*q));
         report(case, ms, p.tak.len(), &format!("query={} qsum={qsum}", p.tak_query.len()));
      }
      "tc_default" => {
         let mut p = TcFullDefault::default();
         p.base = load2(dir, "base.facts", false);
         let ms = timed!(p);
         let (l, r, d) = (p.tcl.len(), p.tcr.len(), p.tc.len());
         report(case, ms, l + r + d, &format!("tcl={l} tcr={r} tc={d}"));
      }
      "tc_par" => {
         let mut p = TcFullPar::default();
         p.base = load2(dir, "base.facts", false).into_iter().collect();
         let ms = timed!(p);
         let (l, r, d) = (p.tcl.len(), p.tcr.len(), p.tc.len());
         report(case, ms, l + r + d, &format!("tcl={l} tcr={r} tc={d}"));
      }
      "tc_single_default" => {
         let mut p = TcSingleDefault::default();
         p.base = load2(dir, "base.facts", false);
         let ms = timed!(p);
         report(case, ms, p.tc.len(), "");
      }
      "tc_single_par" => {
         let mut p = TcSinglePar::default();
         p.base = load2(dir, "base.facts", false).into_iter().collect();
         let ms = timed!(p);
         report(case, ms, p.tc.len(), "");
      }
      "tc_single_trrel" => {
         let mut p = TcSingleTrrel::default();
         p.base = load2(dir, "base.facts", false);
         let ms = timed!(p);
         let n = match &p.__tc_ind_common {
            ascent_byods_rels::trrel_binary_ind::TrRelIndCommon::New { rel, .. } => rel.count_exact(),
            ascent_byods_rels::trrel_binary_ind::TrRelIndCommon::Old { rel, .. } => rel.count_exact(),
         };
         report(case, ms, n, "");
      }
      "tc_single_trrel_uf" => {
         let mut p = TcSingleTrrelUf::default();
         p.base = load2(dir, "base.facts", false);
         let ms = timed!(p);
         report(case, ms, p.__tc_ind_common.count_exact(), "");
      }
      "trans_default" => {
         let mut p = TransDefault::default();
         p.a_in = load2(dir, "A.facts", false);
         let ms = timed!(p);
         report(case, ms, p.a.len(), "");
      }
      "trans_par" => {
         let mut p = TransPar::default();
         p.a_in = load2(dir, "A.facts", false).into_iter().collect();
         let ms = timed!(p);
         report(case, ms, p.a.len(), "");
      }
      "trans_trrel" => {
         let mut p = TransTrrel::default();
         p.a_in = load2(dir, "A.facts", false);
         let ms = timed!(p);
         let n = match &p.__a_ind_common {
            ascent_byods_rels::trrel_binary_ind::TrRelIndCommon::New { rel, .. } => rel.count_exact(),
            ascent_byods_rels::trrel_binary_ind::TrRelIndCommon::Old { rel, .. } => rel.count_exact(),
         };
         report(case, ms, n, "");
      }
      "trans_trrel_uf" => {
         let mut p = TransTrrelUf::default();
         p.a_in = load2(dir, "A.facts", false);
         let ms = timed!(p);
         report(case, ms, p.__a_ind_common.count_exact(), "");
      }
      _ => {
         eprintln!("unknown case '{case}'");
         std::process::exit(2);
      }
   }
}
