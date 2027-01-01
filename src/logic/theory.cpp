#include "logic/pb_utils.hpp"
#include "logic/theory.hpp"
#include "logic/exceptions.hpp"
#include "logic/print_term.hpp"
#include "logic/smtlib_constants.hpp"
#include "logic/term_utils.hpp"
#include "theory/strings/unicode_string.hpp"

#include <algorithm>
#include <cctype>
#include <unordered_set>

namespace helix {

namespace {

uint32_t hash_sorts(uint32_t init, std::span<Sort* const> sorts) {
    uint32_t h = init;
    for (Sort* s : sorts) {
        h = hash_utils::hash_jenkins(h, s->hash_code());
    }
    return h;
}

uint32_t hash_indices(uint32_t init, std::span<const std::string_view> idx) {
    uint32_t h = init;
    for (std::string_view s : idx) {
        h = hash_utils::hash_jenkins(h, hash_utils::hash_string(s));
    }
    return h;
}

uint32_t hash_terms(uint32_t init, std::span<Term* const> terms) {
    uint32_t h = init;
    for (Term* t : terms) {
        h = hash_utils::hash_jenkins(h, t->hash_code());
    }
    return h;
}

bool is_arith_poly_name(std::string_view name) {
    return name == smtlib::PLUS || name == smtlib::MINUS || name == smtlib::MUL ||
           name == smtlib::DIVIDE || name == smtlib::LEQ || name == smtlib::LT ||
           name == smtlib::GEQ || name == smtlib::GT;
}

bool is_bv_cmp_name(std::string_view name) {
    return name == smtlib::BVULT || name == smtlib::BVULE || name == smtlib::BVUGT ||
           name == smtlib::BVUGE || name == smtlib::BVSLT || name == smtlib::BVSLE ||
           name == smtlib::BVSGT || name == smtlib::BVSGE;
}

bool is_bv_bin_name(std::string_view name) {
    return name == smtlib::BVAND || name == smtlib::BVOR || name == smtlib::BVXOR ||
           name == smtlib::BVNAND || name == smtlib::BVNOR || name == smtlib::BVXNOR ||
           name == smtlib::BVADD || name == smtlib::BVSUB || name == smtlib::BVMUL ||
           name == smtlib::BVUDIV || name == smtlib::BVUREM || name == smtlib::BVSDIV ||
           name == smtlib::BVSREM || name == smtlib::BVSMOD || name == smtlib::BVSHL ||
           name == smtlib::BVLSHR || name == smtlib::BVASHR;
}

bool is_bv_overflow_bin(std::string_view name) {
    return name == smtlib::BVUADDO || name == smtlib::BVSADDO ||
           name == smtlib::BVUMULO || name == smtlib::BVSMULO ||
           name == smtlib::BVUSUBO || name == smtlib::BVSSUBO ||
           name == smtlib::BVSDIVO;
}

bool is_bv_unary_name(std::string_view name) {
    return name == smtlib::BVNOT || name == smtlib::BVNEG;
}

bool is_fp_unary_name(std::string_view name) {
    return name == smtlib::FP_ABS || name == smtlib::FP_NEG;
}

bool is_fp_pred_unary_name(std::string_view name) {
    return name == smtlib::FP_IS_NORMAL || name == smtlib::FP_IS_SUBNORMAL ||
           name == smtlib::FP_IS_ZERO || name == smtlib::FP_IS_INFINITE ||
           name == smtlib::FP_IS_NAN || name == smtlib::FP_IS_NEGATIVE ||
           name == smtlib::FP_IS_POSITIVE;
}

bool is_fp_cmp_name(std::string_view name) {
    return name == smtlib::FP_LEQ || name == smtlib::FP_LT ||
           name == smtlib::FP_GEQ || name == smtlib::FP_GT ||
           name == smtlib::FP_EQ;
}

bool is_fp_bin_no_rm_name(std::string_view name) {
    return name == smtlib::FP_REM || name == smtlib::FP_MIN || name == smtlib::FP_MAX;
}

bool is_fp_bin_rm_name(std::string_view name) {
    return name == smtlib::FP_ADD || name == smtlib::FP_SUB ||
           name == smtlib::FP_MUL || name == smtlib::FP_DIV;
}

bool is_fp_unary_rm_name(std::string_view name) {
    return name == smtlib::FP_SQRT || name == smtlib::FP_RTI;
}

bool is_fp_special_const_name(std::string_view name) {
    return name == smtlib::FP_POS_ZERO || name == smtlib::FP_NEG_ZERO ||
           name == smtlib::FP_POS_INF || name == smtlib::FP_NEG_INF ||
           name == smtlib::FP_LIT_NAN;
}

bool is_string_or_regex_op_name(std::string_view name) {
    return name == smtlib::STR_CONCAT || name == smtlib::STR_LEN ||
           name == smtlib::STR_LT || name == smtlib::STR_LEQ ||
           name == smtlib::STR_AT || name == smtlib::STR_SUBSTR ||
           name == smtlib::STR_PREFIXOF || name == smtlib::STR_SUFFIXOF ||
           name == smtlib::STR_CONTAINS || name == smtlib::STR_INDEXOF ||
           name == smtlib::STR_REPLACE || name == smtlib::STR_REPLACE_ALL ||
           name == smtlib::STR_REPLACE_RE || name == smtlib::STR_REPLACE_RE_ALL ||
           name == smtlib::STR_IS_DIGIT || name == smtlib::STR_TO_CODE ||
           name == smtlib::STR_FROM_CODE || name == smtlib::STR_TO_INT ||
           name == smtlib::STR_FROM_INT || name == smtlib::STR_IN_RE ||
           name == smtlib::STR_TO_RE || name == smtlib::RE_NONE ||
           name == smtlib::RE_ALL || name == smtlib::RE_ALLCHAR ||
           name == smtlib::RE_CONCAT || name == smtlib::RE_UNION ||
           name == smtlib::RE_INTER || name == smtlib::RE_DIFF ||
           name == smtlib::RE_STAR || name == smtlib::RE_PLUS ||
           name == smtlib::RE_OPT || name == smtlib::RE_COMP ||
           name == smtlib::RE_RANGE || name == smtlib::RE_POWER ||
           name == smtlib::RE_LOOP || name == smtlib::STR_IN_RE_LEGACY ||
           name == smtlib::STR_TO_RE_LEGACY || name == smtlib::STR_TO_INT_LEGACY ||
           name == smtlib::STR_FROM_INT_LEGACY || name == smtlib::RE_NOSTR_LEGACY;
}

uint32_t parse_positive_u32_index(std::string_view s, std::string_view ctx, uint32_t min_val = 1) {
    if (s.empty()) {
        throw SMTLIBException("Empty numeral index in " + std::string(ctx));
    }
    uint64_t val = 0;
    for (unsigned char c : s) {
        if (!std::isdigit(c)) {
            throw SMTLIBException("Invalid numeral index '" + std::string(s) + "' in " + std::string(ctx));
        }
        val = val * 10 + static_cast<uint64_t>(c - '0');
        if (val > UINT32_MAX) {
            throw SMTLIBException("Index too large '" + std::string(s) + "' in " + std::string(ctx));
        }
    }
    if (val < min_val) {
        throw SMTLIBException("Index must be >= " + std::to_string(min_val) + ", got '" +
                              std::string(s) + "' in " + std::string(ctx));
    }
    return static_cast<uint32_t>(val);
}

constexpr uint32_t kMaxFpExpSize = (sizeof(mp_limb_t) * 8u) - 2u; // 62 on 64-bit, 30 on 32-bit
constexpr uint32_t kMaxFpSigSize = 1u << 24;

void validate_fp_format(uint32_t eb, uint32_t sb) {
    if (eb < 2 || sb < 2) {
        throw SMTLIBException("FloatingPoint exponent and significand sizes must be >= 2, got (" +
                              std::to_string(eb) + " " + std::to_string(sb) + ")");
    }
    if (eb > kMaxFpExpSize) {
        throw SMTLIBException("FloatingPoint exponent size " + std::to_string(eb) +
                              " exceeds maximum supported size " + std::to_string(kMaxFpExpSize));
    }
    if (sb > kMaxFpSigSize) {
        throw SMTLIBException("FloatingPoint significand size " + std::to_string(sb) +
                              " exceeds maximum supported size " + std::to_string(kMaxFpSigSize));
    }
}

bool is_decimal_digits(std::string_view s) noexcept {
    if (s.empty()) return false;
    for (unsigned char c : s) {
        if (!std::isdigit(c)) return false;
    }
    return true;
}

BigInt parse_and_validate_ff_order(std::string_view s) {
    if (!is_decimal_digits(s)) {
        throw SMTLIBException("FiniteField order must be a positive decimal prime numeral, got '" +
                              std::string(s) + "'");
    }
    BigInt p(s);
    if (p < BigInt(2) || mpz_probab_prime_p(p.raw(), 25) == 0) {
        throw SMTLIBException("FiniteField order must be prime, got '" + p.to_string() + "'");
    }
    return p;
}

} // namespace

Theory::Theory() {
    init_base_symbols();
}

Theory::Theory(const Logics& logic) {
    init_base_symbols();
    set_logic(logic);
}

Theory::~Theory() = default;

std::string_view Theory::intern_string(std::string_view sv) {
    auto it = interned_strings_.find(sv);
    if (it != interned_strings_.end()) return it->second;
    std::string_view copy = arena_.copy_string(sv);
    interned_strings_.emplace(copy, copy);
    return copy;
}

TermVariable** Theory::alloc_var_array(std::span<TermVariable* const> vars) {
    if (vars.empty()) return nullptr;
    TermVariable** arr = arena_.allocate_array<TermVariable*>(vars.size());
    std::copy(vars.begin(), vars.end(), arr);
    return arr;
}

Term** Theory::alloc_term_array(std::span<Term* const> terms) {
    if (terms.empty()) return nullptr;
    Term** arr = arena_.allocate_array<Term*>(terms.size());
    std::copy(terms.begin(), terms.end(), arr);
    return arr;
}

Sort** Theory::alloc_sort_array(std::span<Sort* const> sorts) {
    if (sorts.empty()) return nullptr;
    Sort** arr = arena_.allocate_array<Sort*>(sorts.size());
    std::copy(sorts.begin(), sorts.end(), arr);
    return arr;
}

std::string_view* Theory::alloc_string_array(std::span<const std::string_view> strs) {
    if (strs.empty()) return nullptr;
    std::string_view* arr = arena_.allocate_array<std::string_view>(strs.size());
    for (size_t i = 0; i < strs.size(); ++i) {
        arr[i] = intern_string(strs[i]);
    }
    return arr;
}

void Theory::init_base_symbols() {
    SortSymbol* bool_sym = declare_internal_sort(smtlib::BOOL, 0, SortSymbol::FLAG_INTERNAL);
    bool_sym->set_cardinality(2);
    bool_sort_ = get_sort(bool_sym, {}, {});

    FunctionSymbol* true_fun = declare_internal_function(smtlib::TRUE_SYM, {}, bool_sort_, FunctionSymbol::INTERNAL);
    FunctionSymbol* false_fun = declare_internal_function(smtlib::FALSE_SYM, {}, bool_sort_, FunctionSymbol::INTERNAL);
    true_term_ = term(true_fun);
    false_term_ = term(false_fun);

    Sort* b1[1] = {bool_sort_};
    Sort* b2[2] = {bool_sort_, bool_sort_};
    not_fun_ = declare_internal_function(smtlib::NOT, b1, bool_sort_, FunctionSymbol::INTERNAL);
    and_fun_ = declare_internal_function(smtlib::AND, b2, bool_sort_, FunctionSymbol::INTERNAL | FunctionSymbol::LEFTASSOC);
    or_fun_  = declare_internal_function(smtlib::OR,  b2, bool_sort_, FunctionSymbol::INTERNAL | FunctionSymbol::LEFTASSOC);
    implies_fun_ = declare_internal_function(smtlib::IMPLIES, b2, bool_sort_, FunctionSymbol::INTERNAL | FunctionSymbol::RIGHTASSOC);
    xor_fun_ = declare_internal_function(smtlib::XOR, b2, bool_sort_, FunctionSymbol::INTERNAL | FunctionSymbol::LEFTASSOC);

    // Register string / reglan sort placeholders only if requested later
    string_sort_ = nullptr;
    reglan_sort_ = nullptr;
}

void Theory::set_logic(const Logics& logic) {
    logic_ = logic;
    has_logic_ = true;
    init_logic_symbols();
}

void Theory::init_logic_symbols() {
    if (logic_.is_has_integers() || logic_.is_bit_vector() || logic_.is_string()) {
        if (!int_sort_) {
            SortSymbol* int_sym = declare_internal_sort(smtlib::INT, 0,
                SortSymbol::FLAG_INTERNAL | SortSymbol::FLAG_NUMERIC | SortSymbol::FLAG_INFINITE);
            int_sort_ = get_sort(int_sym, {}, {});
        }
        Sort* i1[1] = {int_sort_};
        Sort* i2[2] = {int_sort_, int_sort_};
        declare_internal_function(smtlib::PLUS,   i2, int_sort_, FunctionSymbol::INTERNAL | FunctionSymbol::LEFTASSOC);
        declare_internal_function(smtlib::MINUS,  i1, int_sort_, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::MINUS,  i2, int_sort_, FunctionSymbol::INTERNAL | FunctionSymbol::LEFTASSOC);
        declare_internal_function(smtlib::MUL,    i2, int_sort_, FunctionSymbol::INTERNAL | FunctionSymbol::LEFTASSOC);
        declare_internal_function(smtlib::DIV,    i2, int_sort_, FunctionSymbol::INTERNAL | FunctionSymbol::LEFTASSOC);
        declare_internal_function(smtlib::MOD,    i2, int_sort_, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::ABS,    i1, int_sort_, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::LEQ,    i2, bool_sort_, FunctionSymbol::INTERNAL | FunctionSymbol::CHAINABLE);
        declare_internal_function(smtlib::LT,     i2, bool_sort_, FunctionSymbol::INTERNAL | FunctionSymbol::CHAINABLE);
        declare_internal_function(smtlib::GEQ,    i2, bool_sort_, FunctionSymbol::INTERNAL | FunctionSymbol::CHAINABLE);
        declare_internal_function(smtlib::GT,     i2, bool_sort_, FunctionSymbol::INTERNAL | FunctionSymbol::CHAINABLE);
    }

    if (logic_.is_has_reals() || logic_.is_floating_point()) {
        if (!real_sort_) {
            SortSymbol* real_sym = declare_internal_sort(smtlib::REAL, 0,
                SortSymbol::FLAG_INTERNAL | SortSymbol::FLAG_NUMERIC | SortSymbol::FLAG_INFINITE);
            real_sort_ = get_sort(real_sym, {}, {});
        }
        Sort* r1[1] = {real_sort_};
        Sort* r2[2] = {real_sort_, real_sort_};
        declare_internal_function(smtlib::PLUS,   r2, real_sort_, FunctionSymbol::INTERNAL | FunctionSymbol::LEFTASSOC);
        declare_internal_function(smtlib::MINUS,  r1, real_sort_, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::MINUS,  r2, real_sort_, FunctionSymbol::INTERNAL | FunctionSymbol::LEFTASSOC);
        declare_internal_function(smtlib::MUL,    r2, real_sort_, FunctionSymbol::INTERNAL | FunctionSymbol::LEFTASSOC);
        declare_internal_function(smtlib::DIVIDE, r2, real_sort_, FunctionSymbol::INTERNAL | FunctionSymbol::LEFTASSOC);
        declare_internal_function(smtlib::ABS,    r1, real_sort_, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::LEQ,    r2, bool_sort_, FunctionSymbol::INTERNAL | FunctionSymbol::CHAINABLE);
        declare_internal_function(smtlib::LT,     r2, bool_sort_, FunctionSymbol::INTERNAL | FunctionSymbol::CHAINABLE);
        declare_internal_function(smtlib::GEQ,    r2, bool_sort_, FunctionSymbol::INTERNAL | FunctionSymbol::CHAINABLE);
        declare_internal_function(smtlib::GT,     r2, bool_sort_, FunctionSymbol::INTERNAL | FunctionSymbol::CHAINABLE);
    }

    if (logic_.is_ira()) {
        Sort* i1[1] = {int_sort_};
        Sort* r1[1] = {real_sort_};
        to_real_fun_ = declare_internal_function(smtlib::TO_REAL, i1, real_sort_, FunctionSymbol::INTERNAL);
        to_int_fun_  = declare_internal_function(smtlib::TO_INT,  r1, int_sort_,  FunctionSymbol::INTERNAL);
        is_int_fun_  = declare_internal_function(smtlib::IS_INT,  r1, bool_sort_, FunctionSymbol::INTERNAL);
    }

    if (logic_.is_array()) {
        if (!array_sym_) {
            array_sym_ = declare_internal_sort(smtlib::ARRAY, 2, SortSymbol::FLAG_INTERNAL);
        }
    }

    if (logic_.is_bit_vector() || logic_.is_floating_point()) {
        if (!bitvec_sym_) {
            bitvec_sym_ = declare_internal_sort(smtlib::BITVEC, 0, SortSymbol::FLAG_INTERNAL);
        }
        if (logic_.is_bit_vector()) {
            Sort* i1[1] = {int_sort_};
            Sort* i2[2] = {int_sort_, int_sort_};
            declare_internal_function(smtlib::INTAND, i2, int_sort_, FunctionSymbol::INTERNAL | FunctionSymbol::LEFTASSOC);
            declare_internal_function(smtlib::INTPOW2, i1, int_sort_, FunctionSymbol::INTERNAL);
            declare_internal_function(smtlib::INTLOG2, i1, int_sort_, FunctionSymbol::INTERNAL);
        }
    }

    if (logic_.is_floating_point()) {
        (void)get_rm_sort();
        if (!fp_sym_) {
            fp_sym_ = declare_internal_sort(smtlib::FLOATINGPOINT, 0, SortSymbol::FLAG_INTERNAL);
        }
        auto define_fp_alias = [&](std::string_view alias, uint32_t eb, uint32_t sb) {
            if (!lookup_sort_symbol(alias)) {
                SortSymbol* sym = declare_internal_sort(alias, 0, SortSymbol::FLAG_INTERNAL);
                sym->set_definition(get_fp_sort(eb, sb));
            }
        };
        define_fp_alias(smtlib::FLOAT16, 5, 11);
        define_fp_alias(smtlib::FLOAT32, 8, 24);
        define_fp_alias(smtlib::FLOAT64, 11, 53);
        define_fp_alias(smtlib::FLOAT128, 15, 113);
    }

    if (logic_.is_finite_field()) {
        if (!finite_field_sym_) {
            finite_field_sym_ = declare_internal_sort(smtlib::FINITE_FIELD, 0, SortSymbol::FLAG_INTERNAL);
        }
    }

    if (logic_.is_string()) {
        Sort* s_sort = get_string_sort();
        Sort* r_sort = get_reglan_sort();
        if (!int_sort_) {
            SortSymbol* int_sym = declare_internal_sort(smtlib::INT, 0,
                SortSymbol::FLAG_INTERNAL | SortSymbol::FLAG_NUMERIC | SortSymbol::FLAG_INFINITE);
            int_sort_ = get_sort(int_sym, {}, {});
        }
        Sort* i_sort = int_sort_;

        Sort* s1[1] = {s_sort};
        Sort* s2[2] = {s_sort, s_sort};
        Sort* s3[3] = {s_sort, s_sort, s_sort};
        Sort* si[2] = {s_sort, i_sort};
        Sort* sii[3] = {s_sort, i_sort, i_sort};
        Sort* ssi[3] = {s_sort, s_sort, i_sort};
        Sort* sr[2] = {s_sort, r_sort};
        Sort* srs[3] = {s_sort, r_sort, s_sort};
        Sort* i1[1] = {i_sort};
        Sort* r1[1] = {r_sort};
        Sort* r2[2] = {r_sort, r_sort};

        // SMT-LIB 2.6 String operators
        declare_internal_function(smtlib::STR_CONCAT, s2, s_sort, FunctionSymbol::INTERNAL | FunctionSymbol::LEFTASSOC);
        declare_internal_function(smtlib::STR_LEN, s1, i_sort, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::STR_LT, s2, bool_sort_, FunctionSymbol::INTERNAL | FunctionSymbol::CHAINABLE);
        declare_internal_function(smtlib::STR_LEQ, s2, bool_sort_, FunctionSymbol::INTERNAL | FunctionSymbol::CHAINABLE);
        declare_internal_function(smtlib::STR_AT, si, s_sort, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::STR_SUBSTR, sii, s_sort, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::STR_PREFIXOF, s2, bool_sort_, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::STR_SUFFIXOF, s2, bool_sort_, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::STR_CONTAINS, s2, bool_sort_, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::STR_INDEXOF, ssi, i_sort, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::STR_REPLACE, s3, s_sort, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::STR_REPLACE_ALL, s3, s_sort, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::STR_REPLACE_RE, srs, s_sort, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::STR_REPLACE_RE_ALL, srs, s_sort, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::STR_IS_DIGIT, s1, bool_sort_, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::STR_TO_CODE, s1, i_sort, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::STR_FROM_CODE, i1, s_sort, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::STR_TO_INT, s1, i_sort, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::STR_FROM_INT, i1, s_sort, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::STR_IN_RE, sr, bool_sort_, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::STR_TO_RE, s1, r_sort, FunctionSymbol::INTERNAL);

        // SMT-LIB 2.6 RegLan operators
        declare_internal_function(smtlib::RE_NONE, {}, r_sort, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::RE_ALL, {}, r_sort, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::RE_ALLCHAR, {}, r_sort, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::RE_CONCAT, r2, r_sort, FunctionSymbol::INTERNAL | FunctionSymbol::LEFTASSOC);
        declare_internal_function(smtlib::RE_UNION, r2, r_sort, FunctionSymbol::INTERNAL | FunctionSymbol::LEFTASSOC);
        declare_internal_function(smtlib::RE_INTER, r2, r_sort, FunctionSymbol::INTERNAL | FunctionSymbol::LEFTASSOC);
        declare_internal_function(smtlib::RE_DIFF, r2, r_sort, FunctionSymbol::INTERNAL | FunctionSymbol::LEFTASSOC);
        declare_internal_function(smtlib::RE_STAR, r1, r_sort, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::RE_PLUS, r1, r_sort, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::RE_OPT, r1, r_sort, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::RE_COMP, r1, r_sort, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::RE_RANGE, s2, r_sort, FunctionSymbol::INTERNAL);

        // Legacy SMT-LIB aliases
        declare_internal_function(smtlib::STR_IN_RE_LEGACY, sr, bool_sort_, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::STR_TO_RE_LEGACY, s1, r_sort, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::STR_TO_INT_LEGACY, s1, i_sort, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::STR_FROM_INT_LEGACY, i1, s_sort, FunctionSymbol::INTERNAL);
        declare_internal_function(smtlib::RE_NOSTR_LEGACY, {}, r_sort, FunctionSymbol::INTERNAL);

        // Indexed regex factories: (_ re.^ n) and (_ re.loop n1 n2)
        register_fun_factory(smtlib::RE_POWER,
            [](Theory& th, std::string_view /*name*/,
               std::span<const std::string_view> indices,
               std::span<Sort* const> param_sorts,
               Sort* /*ret_sort*/) -> FunctionSymbol* {
                if (indices.size() != 1) {
                    throw SMTLIBException("'re.^' expects exactly one numeral index");
                }
                (void)parse_positive_u32_index(indices[0], "re.^", 0);
                if (param_sorts.size() != 1 || !param_sorts[0]->is_reglan_sort()) {
                    throw SMTLIBException("'re.^' expects one RegLan argument");
                }
                Sort* r = th.get_reglan_sort();
                Sort* p1[1] = {r};
                return th.declare_internal_function(smtlib::RE_POWER, indices, p1, r, FunctionSymbol::INTERNAL);
            });

        register_fun_factory(smtlib::RE_LOOP,
            [](Theory& th, std::string_view /*name*/,
               std::span<const std::string_view> indices,
               std::span<Sort* const> param_sorts,
               Sort* /*ret_sort*/) -> FunctionSymbol* {
                if (indices.size() != 2) {
                    throw SMTLIBException("'re.loop' expects exactly two numeral indices");
                }
                (void)parse_positive_u32_index(indices[0], "re.loop", 0);
                (void)parse_positive_u32_index(indices[1], "re.loop", 0);
                if (param_sorts.size() != 1 || !param_sorts[0]->is_reglan_sort()) {
                    throw SMTLIBException("'re.loop' expects one RegLan argument");
                }
                Sort* r = th.get_reglan_sort();
                Sort* p1[1] = {r};
                return th.declare_internal_function(smtlib::RE_LOOP, indices, p1, r, FunctionSymbol::INTERNAL);
            });
    }
}

void Theory::push() {
    if (global_declarations_) {
        scope_was_global_.push_back(true);
        return;
    }
    scope_was_global_.push_back(false);
    declared_sorts_.begin_scope();
    declared_funs_.begin_scope();
    dt_ctors_.begin_scope();
    dt_sels_.begin_scope();
    declared_fun_order_marks_.push_back(declared_fun_order_.size());
}

void Theory::pop() {
    if (!scope_was_global_.empty()) {
        bool was_global = scope_was_global_.back();
        scope_was_global_.pop_back();
        if (was_global) return;
    } else if (global_declarations_) {
        return;
    }
    declared_sorts_.end_scope();
    declared_funs_.end_scope();
    dt_ctors_.end_scope();
    dt_sels_.end_scope();
    if (!declared_fun_order_marks_.empty()) {
        size_t mark = declared_fun_order_marks_.back();
        declared_fun_order_marks_.pop_back();
        declared_fun_order_.resize(mark);
    }
}

void Theory::reset() {
    arena_.reset(true);
    const_pool_.clear();
    annot_pool_.clear();
    annot_vec_pool_.clear();
    match_pool_.clear();
    match_case_pool_.clear();
    sort_sym_pool_.clear();
    owned_strings_.clear();
    interned_strings_.clear();
    declared_sorts_.clear();
    declared_funs_.clear();
    dt_ctors_.clear();
    dt_sels_.clear();
    declared_fun_order_.clear();
    declared_fun_order_marks_.clear();
    scope_was_global_.clear();
    fun_factories_.clear();
    sort_cache_.clear();
    fun_cache_.clear();
    term_cache_.clear();
    tv_cache_.clear();
    let_cache_.clear();
    model_value_cache_.clear();
    sort_var_cache_.clear();
    tc_base_rel_.clear();
    tc_index_aliases_.clear();
    all_funs_.clear();
    all_sorts_.clear();

    next_sort_sym_id_ = next_sort_id_ = next_fun_id_ = next_term_id_ = 0;
    next_fresh_var_id_ = next_fresh_fun_id_ = 0;
    has_logic_ = false;
    bool_sort_ = int_sort_ = real_sort_ = rm_sort_ = string_sort_ = reglan_sort_ = nullptr;
    array_sym_ = bitvec_sym_ = fp_sym_ = finite_field_sym_ = nullptr;
    true_term_ = false_term_ = nullptr;
    rm_rne_term_ = rm_rna_term_ = rm_rtp_term_ = rm_rtn_term_ = rm_rtz_term_ = nullptr;
    and_fun_ = or_fun_ = not_fun_ = implies_fun_ = xor_fun_ = nullptr;
    to_real_fun_ = to_int_fun_ = is_int_fun_ = nullptr;
    init_base_symbols();
}

SortSymbol* Theory::lookup_sort_symbol(std::string_view name) const {
    auto* p = declared_sorts_.find_ptr(name);
    return p ? *p : nullptr;
}

SortSymbol* Theory::declare_internal_sort(std::string_view name, uint32_t arity, uint32_t flags) {
    if (auto* existing = lookup_sort_symbol(name)) {
        return existing;
    }
    std::string_view iname = intern_string(name);
    uint32_t h = hash_utils::hash_string(iname);
    sort_sym_pool_.emplace_back(this, next_sort_sym_id_++, iname, arity, nullptr, flags, h);
    SortSymbol* sym = &sort_sym_pool_.back();
    declared_sorts_.put(iname, sym);
    return sym;
}

SortSymbol* Theory::declare_sort(std::string_view name, uint32_t arity) {
    if (lookup_sort_symbol(name) != nullptr) {
        throw SMTLIBException("Sort " + std::string(name) + " already declared");
    }
    std::string_view iname = intern_string(name);
    uint32_t h = hash_utils::hash_string(iname);
    sort_sym_pool_.emplace_back(this, next_sort_sym_id_++, iname, arity, nullptr, SortSymbol::FLAG_INFINITE, h);
    SortSymbol* sym = &sort_sym_pool_.back();
    declared_sorts_.put(iname, sym);
    return sym;
}

void Theory::define_sort(std::string_view name, std::span<Sort* const> params, Sort* def) {
    if (lookup_sort_symbol(name) != nullptr) {
        throw SMTLIBException("Sort " + std::string(name) + " already declared");
    }
    std::string_view iname = intern_string(name);
    uint32_t h = hash_utils::hash_string(iname);
    sort_sym_pool_.emplace_back(this, next_sort_sym_id_++, iname, static_cast<uint32_t>(params.size()), def, 0, h);
    SortSymbol* sym = &sort_sym_pool_.back();
    declared_sorts_.put(iname, sym);
}

Sort* Theory::create_sort_variable(std::string_view name, uint32_t pos) {
    std::string key = std::string(name) + "#" + std::to_string(pos);
    std::string_view ikey = intern_string(key);
    auto it = sort_var_cache_.find(ikey);
    if (it != sort_var_cache_.end()) return it->second;
    std::string_view iname = intern_string(name);
    uint32_t h = hash_utils::hash_jenkins(hash_utils::hash_string(iname), pos);
    sort_sym_pool_.emplace_back(this, next_sort_sym_id_++, iname, 0, nullptr, SortSymbol::FLAG_SORT_VAR, h);
    SortSymbol* sym = &sort_sym_pool_.back();
    sym->set_sort_var_pos(pos);
    Sort* s = make_sort_internal(sym, {}, {});
    sort_var_cache_.emplace(ikey, s);
    return s;
}

Sort* Theory::compute_real_sort(Sort* s) {
    if (!s->symbol()->is_defined()) {
        // Also normalize child args
        if (s->num_args() == 0) return s;
        bool changed = false;
        std::vector<Sort*> real_args(s->num_args());
        for (uint32_t i = 0; i < s->num_args(); ++i) {
            real_args[i] = s->args()[i]->real_sort();
            if (real_args[i] != s->args()[i]) changed = true;
        }
        if (!changed) return s;
        return make_sort_internal(s->symbol(), s->indices(), real_args);
    }
    Sort* def = s->symbol()->definition();
    Sort* mapped = def->map_sort(s->args());
    return mapped->real_sort();
}

Sort* Theory::make_sort_internal(SortSymbol* sym, std::span<const std::string_view> indices,
                                 std::span<Sort* const> args) {
    uint32_t h = hash_sorts(sym->hash_code(), args);
    h = hash_indices(h, indices);
    auto& bucket = sort_cache_[h];
    for (Sort* s : bucket) {
        if (s->symbol() == sym && s->num_indices() == indices.size() && s->num_args() == args.size()) {
            bool eq = true;
            for (size_t i = 0; i < indices.size(); ++i) {
                if (s->indices()[i] != indices[i]) { eq = false; break; }
            }
            if (eq) {
                for (size_t i = 0; i < args.size(); ++i) {
                    if (s->args()[i] != args[i]) { eq = false; break; }
                }
            }
            if (eq) return s;
        }
    }
    std::string_view* idx_arr = alloc_string_array(indices);
    Sort** arg_arr = alloc_sort_array(args);
    Sort* s = arena_.create<Sort>(sym, next_sort_id_++,
                                  std::span<const std::string_view>(idx_arr, indices.size()),
                                  std::span<Sort* const>(arg_arr, args.size()), h);
    bucket.push_back(s);
    all_sorts_.push_back(s);
    if (sym->is_defined() || (!args.empty())) {
        Sort* rs = compute_real_sort(s);
        s->set_real_sort(rs);
    }
    return s;
}

Sort* Theory::get_sort(SortSymbol* sym, std::span<const std::string_view> indices,
                       std::span<Sort* const> args) {
    if (!sym->is_sort_variable() && args.size() != sym->num_params()) {
        throw SMTLIBException("Wrong number of sort arguments for sort " + std::string(sym->name()));
    }
    if (finite_field_sym_ && sym == finite_field_sym_) {
        if (indices.size() != 1 || !args.empty()) {
            throw SMTLIBException("FiniteField sort expects exactly one prime index");
        }
        return get_finite_field_sort(parse_and_validate_ff_order(indices[0]));
    }
    if (fp_sym_ && sym == fp_sym_) {
        if (indices.size() != 2 || !args.empty()) {
            throw SMTLIBException("FloatingPoint sort expects exactly two numeral indices (eb sb)");
        }
        uint32_t eb = parse_positive_u32_index(indices[0], "FloatingPoint sort", 2);
        uint32_t sb = parse_positive_u32_index(indices[1], "FloatingPoint sort", 2);
        return get_fp_sort(eb, sb);
    }
    if (bitvec_sym_ && sym == bitvec_sym_) {
        if (indices.size() != 1 || !args.empty()) {
            throw SMTLIBException("BitVec sort expects exactly one positive numeral index");
        }
        uint32_t w = parse_positive_u32_index(indices[0], "BitVec sort", 1);
        return get_bitvec_sort(w);
    }
    return make_sort_internal(sym, indices, args);
}

Sort* Theory::get_sort(std::string_view name, std::span<Sort* const> args) {
    return get_sort(name, {}, args);
}

Sort* Theory::get_sort(std::string_view name, std::span<const std::string_view> indices,
                       std::span<Sort* const> args) {
    SortSymbol* sym = lookup_sort_symbol(name);
    if (!sym) {
        throw SMTLIBException("Sort " + std::string(name) + " not declared");
    }
    return get_sort(sym, indices, args);
}

Sort* Theory::get_array_sort(Sort* index_sort, Sort* elem_sort) {
    if (!array_sym_) {
        array_sym_ = declare_internal_sort(smtlib::ARRAY, 2, SortSymbol::FLAG_INTERNAL);
    }
    Sort* args[2] = {index_sort->real_sort(), elem_sort->real_sort()};
    return make_sort_internal(array_sym_, {}, args);
}

Sort* Theory::get_bitvec_sort(uint32_t width) {
    if (!bitvec_sym_) {
        bitvec_sym_ = declare_internal_sort(smtlib::BITVEC, 0, SortSymbol::FLAG_INTERNAL);
    }
    std::string ws = std::to_string(width);
    std::string_view idx[1] = {ws};
    return make_sort_internal(bitvec_sym_, idx, {});
}

Sort* Theory::get_fp_sort(uint32_t eb, uint32_t sb) {
    validate_fp_format(eb, sb);
    if (!fp_sym_) {
        fp_sym_ = declare_internal_sort(smtlib::FLOATINGPOINT, 0, SortSymbol::FLAG_INTERNAL);
    }
    std::string es = std::to_string(eb);
    std::string ss = std::to_string(sb);
    std::string_view idx[2] = {es, ss};
    return make_sort_internal(fp_sym_, idx, {});
}

Sort* Theory::get_rm_sort() {
    if (!rm_sort_) {
        SortSymbol* rm_sym = declare_internal_sort(smtlib::ROUNDINGMODE, 0, SortSymbol::FLAG_INTERNAL);
        rm_sym->set_cardinality(5);
        rm_sort_ = get_sort(rm_sym, {}, {});
        rm_rne_term_ = term(declare_internal_function(smtlib::RNE, {}, rm_sort_, FunctionSymbol::INTERNAL));
        rm_rna_term_ = term(declare_internal_function(smtlib::RNA, {}, rm_sort_, FunctionSymbol::INTERNAL));
        rm_rtp_term_ = term(declare_internal_function(smtlib::RTP, {}, rm_sort_, FunctionSymbol::INTERNAL));
        rm_rtn_term_ = term(declare_internal_function(smtlib::RTN, {}, rm_sort_, FunctionSymbol::INTERNAL));
        rm_rtz_term_ = term(declare_internal_function(smtlib::RTZ, {}, rm_sort_, FunctionSymbol::INTERNAL));
    }
    return rm_sort_;
}

Sort* Theory::get_string_sort() {
    if (!string_sort_) {
        SortSymbol* ssym = declare_internal_sort(smtlib::STRING, 0,
            SortSymbol::FLAG_INTERNAL | SortSymbol::FLAG_INFINITE);
        string_sort_ = get_sort(ssym, {}, {});
    }
    return string_sort_;
}

Sort* Theory::get_reglan_sort() {
    if (!reglan_sort_) {
        SortSymbol* rsym = declare_internal_sort(smtlib::REGLAN, 0,
            SortSymbol::FLAG_INTERNAL | SortSymbol::FLAG_INFINITE);
        reglan_sort_ = get_sort(rsym, {}, {});
    }
    return reglan_sort_;
}

Sort* Theory::get_finite_field_sort(const BigInt& order) {
    if (order < BigInt(2) || mpz_probab_prime_p(order.raw(), 25) == 0) {
        throw SMTLIBException("FiniteField order must be prime, got '" + order.to_string() + "'");
    }
    if (!finite_field_sym_) {
        finite_field_sym_ = declare_internal_sort(smtlib::FINITE_FIELD, 0, SortSymbol::FLAG_INTERNAL);
    }
    std::string ps = order.to_string();
    std::string_view idx[1] = {ps};
    return make_sort_internal(finite_field_sym_, idx, {});
}

SortSymbol* Theory::declare_datatype_symbol(std::string_view name, uint32_t arity) {
    if (lookup_sort_symbol(name) != nullptr) {
        throw SMTLIBException("Sort " + std::string(name) + " already declared");
    }
    std::string_view iname = intern_string(name);
    uint32_t h = hash_utils::hash_string(iname);
    sort_sym_pool_.emplace_back(this, next_sort_sym_id_++, iname, arity, nullptr, SortSymbol::FLAG_DATATYPE, h);
    SortSymbol* sym = &sort_sym_pool_.back();
    declared_sorts_.put(iname, sym);
    return sym;
}

void Theory::register_datatype_constructors(SortSymbol* dt_sym,
                                            std::vector<Sort*> params,
                                            std::vector<DataTypeConstructor> ctors) {
    dt_sym->set_datatype_info(std::move(params), std::move(ctors));
    // Register all constructors & selectors (monomorphic and parametric) for lookup/unification.
    auto& ctor_vec = dt_sym->dt_constructors_mut();
    for (size_t ci = 0; ci < ctor_vec.size(); ++ci) {
        auto& c = ctor_vec[ci];
        dt_ctors_.put(c.name, DTCtorRef{dt_sym, ci});
        for (size_t si = 0; si < c.selectors.size(); ++si) {
            dt_sels_.put(c.selectors[si], DTSelRef{dt_sym, ci, si});
        }
    }
    // Actual constructor/selector/tester FunctionSymbols for parametric DTs are instantiated on demand per ground sort;
    // monomorphic ones are eagerly created and registered in declared_funs_.
    if (dt_sym->num_params() == 0) {
        Sort* dt_sort = get_sort(dt_sym, {}, {});
        for (auto& c : ctor_vec) {
            std::vector<Sort*> sel_sorts;
            sel_sorts.reserve(c.selector_sorts.size());
            for (Sort* ss : c.selector_sorts) sel_sorts.push_back(ss->real_sort());
            c.ctor_sym = make_fun_symbol(c.name, {}, sel_sorts, dt_sort, {}, nullptr, FunctionSymbol::CONSTRUCTOR);
            declared_funs_.put(c.ctor_sym->name(), c.ctor_sym);
            declared_fun_order_.push_back(c.ctor_sym);
            c.sel_syms.clear();
            for (size_t i = 0; i < c.selectors.size(); ++i) {
                Sort* p1[1] = {dt_sort};
                FunctionSymbol* fs = make_fun_symbol(c.selectors[i], {}, p1, sel_sorts[i], {}, nullptr, FunctionSymbol::SELECTOR);
                declared_funs_.put(fs->name(), fs);
                declared_fun_order_.push_back(fs);
                c.sel_syms.push_back(fs);
            }
            std::string_view idx[1] = {c.name};
            Sort* p1[1] = {dt_sort};
            c.tester_sym = make_fun_symbol(smtlib::IS, idx, p1, bool_sort_, {}, nullptr, FunctionSymbol::INTERNAL | FunctionSymbol::TESTER);
        }
    }
}

FunctionSymbol* Theory::instantiate_dt_constructor(SortSymbol* dt_sym, size_t ctor_idx,
                                                   std::span<Sort* const> dt_args) {
    const auto& c = dt_sym->dt_constructors()[ctor_idx];
    if (dt_sym->num_params() == 0 && c.ctor_sym) return c.ctor_sym;
    Sort* dt_sort = get_sort(dt_sym, {}, dt_args)->real_sort();
    std::vector<Sort*> sel_sorts;
    sel_sorts.reserve(c.selector_sorts.size());
    for (Sort* ss : c.selector_sorts) {
        sel_sorts.push_back(ss->map_sort(dt_args)->real_sort());
    }
    return make_fun_symbol(c.name, {}, sel_sorts, dt_sort, {}, nullptr, FunctionSymbol::CONSTRUCTOR);
}

FunctionSymbol* Theory::instantiate_dt_selector(SortSymbol* dt_sym, size_t ctor_idx, size_t sel_idx,
                                                std::span<Sort* const> dt_args) {
    const auto& c = dt_sym->dt_constructors()[ctor_idx];
    if (dt_sym->num_params() == 0 && sel_idx < c.sel_syms.size() && c.sel_syms[sel_idx]) {
        return c.sel_syms[sel_idx];
    }
    Sort* dt_sort = get_sort(dt_sym, {}, dt_args)->real_sort();
    Sort* sr = c.selector_sorts[sel_idx]->map_sort(dt_args)->real_sort();
    Sort* p1[1] = {dt_sort};
    return make_fun_symbol(c.selectors[sel_idx], {}, p1, sr, {}, nullptr, FunctionSymbol::SELECTOR);
}

FunctionSymbol* Theory::instantiate_dt_tester(SortSymbol* dt_sym, std::string_view ctor_name,
                                              Sort* dt_sort) {
    Sort* rs = dt_sort->real_sort();
    if (dt_sym->num_params() == 0) {
        for (const auto& c : dt_sym->dt_constructors()) {
            if (c.name == ctor_name && c.tester_sym) return c.tester_sym;
        }
    }
    std::string_view idx[1] = {ctor_name};
    Sort* p1[1] = {rs};
    return make_fun_symbol(smtlib::IS, idx, p1, bool_sort_, {}, nullptr, FunctionSymbol::INTERNAL | FunctionSymbol::TESTER);
}

void Theory::declare_datatypes(const std::vector<RawDatatypeDecl>& decls) {
    std::vector<SortSymbol*> syms;
    for (const auto& d : decls) {
        syms.push_back(declare_datatype_symbol(d.name, static_cast<uint32_t>(d.sort_params.size())));
    }
    for (size_t i = 0; i < decls.size(); ++i) {
        std::vector<DataTypeConstructor> ctors;
        for (const auto& rc : decls[i].ctors) {
            DataTypeConstructor c;
            c.name = intern_string(rc.name);
            for (const auto& s : rc.selectors) c.selectors.push_back(intern_string(s));
            c.selector_sorts = rc.selector_sorts;
            ctors.push_back(std::move(c));
        }
        register_datatype_constructors(syms[i], decls[i].sort_params, std::move(ctors));
    }
}

FunctionSymbol* Theory::make_fun_symbol(std::string_view name,
                                        std::span<const std::string_view> indices,
                                        std::span<Sort* const> param_sorts,
                                        Sort* ret_sort,
                                        std::span<TermVariable* const> def_vars,
                                        Term* def,
                                        uint32_t flags) {
    std::string_view iname = intern_string(name);
    uint32_t h = hash_sorts(hash_utils::hash_string(iname), param_sorts);
    h = hash_indices(h, indices);
    if (ret_sort) h = hash_utils::hash_jenkins(h, ret_sort->hash_code());

    auto& bucket = fun_cache_[h];
    for (FunctionSymbol* f : bucket) {
        if (f->matches_signature(iname, indices, param_sorts, ret_sort)) {
            if (!def && !f->is_defined()) return f;
            if (def && f->is_defined() && f->definition() == def &&
                f->definition_vars().size() == def_vars.size()) {
                bool same_vars = true;
                for (size_t i = 0; i < def_vars.size(); ++i) {
                    if (f->definition_vars()[i] != def_vars[i]) { same_vars = false; break; }
                }
                if (same_vars) return f;
            }
            if (f->is_intern() && (flags & FunctionSymbol::INTERNAL) != 0) return f;
        }
    }

    std::string_view* idx_arr = alloc_string_array(indices);
    Sort** ps_arr = alloc_sort_array(param_sorts);
    TermVariable** dv_arr = alloc_var_array(def_vars);
    FunctionSymbol* fs = arena_.create<FunctionSymbol>(
        next_fun_id_++, iname,
        std::span<const std::string_view>(idx_arr, indices.size()),
        std::span<Sort* const>(ps_arr, param_sorts.size()),
        ret_sort,
        std::span<TermVariable* const>(dv_arr, def_vars.size()),
        def, flags, h);
    bucket.push_back(fs);
    all_funs_.push_back(fs);
    return fs;
}

FunctionSymbol* Theory::declare_internal_function(std::string_view name,
                                                  std::span<Sort* const> param_sorts,
                                                  Sort* return_sort, uint32_t flags) {
    return declare_internal_function(name, {}, param_sorts, return_sort, flags);
}

FunctionSymbol* Theory::declare_internal_function(std::string_view name,
                                                  std::span<const std::string_view> indices,
                                                  std::span<Sort* const> param_sorts,
                                                  Sort* return_sort, uint32_t flags) {
    std::vector<Sort*> real_ps(param_sorts.size());
    for (size_t i = 0; i < param_sorts.size(); ++i) real_ps[i] = param_sorts[i]->real_sort();
    Sort* real_ret = return_sort ? return_sort->real_sort() : nullptr;
    return make_fun_symbol(name, indices, real_ps, real_ret, {}, nullptr, flags | FunctionSymbol::INTERNAL);
}

FunctionSymbol* Theory::declare_fun(std::string_view name, std::span<Sort* const> param_sorts, Sort* return_sort) {
    if (declared_funs_.contains(name)) {
        throw SMTLIBException("Function " + std::string(name) + " already declared");
    }
    std::vector<Sort*> real_ps(param_sorts.size());
    for (size_t i = 0; i < param_sorts.size(); ++i) real_ps[i] = param_sorts[i]->real_sort();
    FunctionSymbol* fs = make_fun_symbol(name, {}, real_ps, return_sort->real_sort(), {}, nullptr, 0);
    declared_funs_.put(fs->name(), fs);
    declared_fun_order_.push_back(fs);
    return fs;
}

FunctionSymbol* Theory::define_fun(std::string_view name, std::span<TermVariable* const> params,
                                   Sort* return_sort, Term* definition) {
    if (declared_funs_.contains(name)) {
        throw SMTLIBException("Function " + std::string(name) + " already declared");
    }
    Sort* real_ret = return_sort->real_sort();
    if (!definition->sort()->equals_sort(real_ret)) {
        if (is_ira() && real_ret->is_real_sort() && definition->sort()->is_int_sort()) {
            definition = promote_to_real(definition);
        } else {
            throw SMTLIBException("Definition sort mismatch in define-fun " + std::string(name));
        }
    }
    std::vector<Sort*> ps;
    ps.reserve(params.size());
    for (TermVariable* v : params) ps.push_back(v->sort()->real_sort());
    FunctionSymbol* fs = make_fun_symbol(name, {}, ps, real_ret, params, definition, 0);
    declared_funs_.put(fs->name(), fs);
    declared_fun_order_.push_back(fs);
    has_defined_funs_ = true;
    return fs;
}

FunctionSymbol* Theory::lookup_declared_fun(std::string_view name) const {
    auto* p = declared_funs_.find_ptr(name);
    return p ? *p : nullptr;
}

void Theory::register_fun_factory(std::string_view name, FunFactoryFn fn) {
    fun_factories_[intern_string(name)] = std::move(fn);
}

bool Theory::is_model_value_name(std::string_view name) const noexcept {
    if (name.size() < 2 || name[0] != '@') return false;
    for (size_t i = 1; i < name.size(); ++i) {
        if (!std::isdigit(static_cast<unsigned char>(name[i]))) return false;
    }
    return true;
}

FunctionSymbol* Theory::get_or_create_model_value(std::string_view name, Sort* sort) {
    Sort* rs = sort->real_sort();
    std::string key = std::string(name) + ":" + std::to_string(rs->id());
    std::string_view ikey = intern_string(key);
    auto it = model_value_cache_.find(ikey);
    if (it != model_value_cache_.end()) return it->second;
    FunctionSymbol* fs = make_fun_symbol(name, {}, {}, rs, {}, nullptr,
                                         FunctionSymbol::INTERNAL | FunctionSymbol::MODELVALUE | FunctionSymbol::RETURNOVERLOAD);
    model_value_cache_.emplace(ikey, fs);
    return fs;
}

FunctionSymbol* Theory::get_or_create_fresh_aux_fun(std::string_view prefix,
                                                    std::span<Sort* const> param_sorts,
                                                    Sort* ret_sort,
                                                    uint32_t flags) {
    std::string name = std::string(prefix) + "." + std::to_string(next_fresh_fun_id_++);
    std::vector<Sort*> real_ps(param_sorts.size());
    for (size_t i = 0; i < param_sorts.size(); ++i) real_ps[i] = param_sorts[i]->real_sort();
    return make_fun_symbol(name, {}, real_ps, ret_sort->real_sort(), {}, nullptr, flags);
}

FunctionSymbol* Theory::get_or_create_instantiated_fun(std::string_view name,
                                                       std::span<const std::string_view> indices,
                                                       std::span<Sort* const> param_sorts,
                                                       Sort* ret_sort,
                                                       uint32_t flags) {
    std::vector<Sort*> real_ps(param_sorts.size());
    for (size_t i = 0; i < param_sorts.size(); ++i) real_ps[i] = param_sorts[i]->real_sort();
    return make_fun_symbol(name, indices, real_ps, ret_sort->real_sort(), {}, nullptr, flags);
}

FunctionSymbol* Theory::get_equals_fun(Sort* s) {
    Sort* rs = s->real_sort();
    Sort* p2[2] = {rs, rs};
    return make_fun_symbol(smtlib::EQUALS, {}, p2, bool_sort_, {}, nullptr,
                           FunctionSymbol::INTERNAL | FunctionSymbol::CHAINABLE);
}

FunctionSymbol* Theory::get_distinct_fun(Sort* s) {
    Sort* rs = s->real_sort();
    Sort* p2[2] = {rs, rs};
    return make_fun_symbol(smtlib::DISTINCT, {}, p2, bool_sort_, {}, nullptr,
                           FunctionSymbol::INTERNAL | FunctionSymbol::PAIRWISE);
}

FunctionSymbol* Theory::get_ite_fun(Sort* s) {
    Sort* rs = s->real_sort();
    Sort* p3[3] = {bool_sort_, rs, rs};
    return make_fun_symbol(smtlib::ITE, {}, p3, rs, {}, nullptr, FunctionSymbol::INTERNAL);
}

FunctionSymbol* Theory::get_select_fun(Sort* array_sort) {
    Sort* rs = array_sort->real_sort();
    Sort* p2[2] = {rs, rs->args()[0]};
    return make_fun_symbol(smtlib::SELECT, {}, p2, rs->args()[1], {}, nullptr, FunctionSymbol::INTERNAL);
}

FunctionSymbol* Theory::get_store_fun(Sort* array_sort) {
    Sort* rs = array_sort->real_sort();
    Sort* p3[3] = {rs, rs->args()[0], rs->args()[1]};
    return make_fun_symbol(smtlib::STORE, {}, p3, rs, {}, nullptr, FunctionSymbol::INTERNAL);
}

FunctionSymbol* Theory::get_const_array_fun(Sort* array_sort) {
    Sort* rs = array_sort->real_sort();
    Sort* p1[1] = {rs->args()[1]};
    return make_fun_symbol(smtlib::CONST_SYM, {}, p1, rs, {}, nullptr,
                           FunctionSymbol::INTERNAL | FunctionSymbol::RETURNOVERLOAD);
}

FunctionSymbol* Theory::get_diff_fun(Sort* array_sort) {
    Sort* rs = array_sort->real_sort();
    Sort* p2[2] = {rs, rs};
    return make_fun_symbol(smtlib::DIFF, {}, p2, rs->args()[0], {}, nullptr, FunctionSymbol::INTERNAL);
}

FunctionSymbol* Theory::get_intern_eq_fun(Sort* s) {
    Sort* rs = s->real_sort();
    Sort* p2[2] = {rs, rs};
    return make_fun_symbol("@eq", {}, p2, bool_sort_, {}, nullptr, FunctionSymbol::INTERNAL);
}

FunctionSymbol* Theory::get_to_real_fun() {
    if (!to_real_fun_) {
        if (!int_sort_ || !real_sort_) {
            throw SMTLIBException("Operator 'to_real' is not allowed in logic " + logic_.name());
        }
        Sort* i1[1] = {int_sort_};
        to_real_fun_ = declare_internal_function(smtlib::TO_REAL, i1, real_sort_, FunctionSymbol::INTERNAL);
    }
    return to_real_fun_;
}

FunctionSymbol* Theory::get_to_int_fun() {
    if (!to_int_fun_) {
        if (!int_sort_ || !real_sort_) {
            throw SMTLIBException("Operator 'to_int' is not allowed in logic " + logic_.name());
        }
        Sort* r1[1] = {real_sort_};
        to_int_fun_ = declare_internal_function(smtlib::TO_INT, r1, int_sort_, FunctionSymbol::INTERNAL);
    }
    return to_int_fun_;
}

FunctionSymbol* Theory::get_is_int_fun() {
    if (!is_int_fun_) {
        if (!int_sort_ || !real_sort_) {
            throw SMTLIBException("Operator 'is_int' is not allowed in logic " + logic_.name());
        }
        Sort* r1[1] = {real_sort_};
        is_int_fun_ = declare_internal_function(smtlib::IS_INT, r1, bool_sort_, FunctionSymbol::INTERNAL);
    }
    return is_int_fun_;
}

Theory::SpecialRelationKind Theory::special_relation_kind(const FunctionSymbol* fn) noexcept {
    if (!fn || !fn->is_special_relation()) return SpecialRelationKind::None;
    std::string_view nm = fn->name();
    if (nm == smtlib::PARTIAL_ORDER) return SpecialRelationKind::PartialOrder;
    if (nm == smtlib::LINEAR_ORDER) return SpecialRelationKind::LinearOrder;
    if (nm == smtlib::PIECEWISE_LINEAR_ORDER) return SpecialRelationKind::PiecewiseLinearOrder;
    if (nm == smtlib::TREE_ORDER) return SpecialRelationKind::TreeOrder;
    if (nm == smtlib::TRANSITIVE_CLOSURE) return SpecialRelationKind::TransitiveClosure;
    return SpecialRelationKind::None;
}

bool Theory::is_special_relation_name(std::string_view name) noexcept {
    return name == smtlib::PARTIAL_ORDER ||
           name == smtlib::LINEAR_ORDER ||
           name == smtlib::PIECEWISE_LINEAR_ORDER ||
           name == smtlib::TREE_ORDER ||
           name == smtlib::TRANSITIVE_CLOSURE;
}

FunctionSymbol* Theory::mk_special_relation(SpecialRelationKind kind, Sort* elem_sort, uint32_t index) {
    if (!elem_sort) throw SMTLIBException("Null sort in special relation");
    std::string_view nm;
    switch (kind) {
        case SpecialRelationKind::PartialOrder: nm = smtlib::PARTIAL_ORDER; break;
        case SpecialRelationKind::LinearOrder: nm = smtlib::LINEAR_ORDER; break;
        case SpecialRelationKind::PiecewiseLinearOrder: nm = smtlib::PIECEWISE_LINEAR_ORDER; break;
        case SpecialRelationKind::TreeOrder: nm = smtlib::TREE_ORDER; break;
        default: throw SMTLIBException("Invalid special relation kind");
    }
    Sort* s = elem_sort->real_sort();
    Sort* p2[2] = {s, s};
    std::string idx_str = std::to_string(index);
    std::string_view idx_sv = intern_string(idx_str);
    std::string_view idxs[1] = {idx_sv};
    return make_fun_symbol(nm, idxs, p2, bool_sort_, {}, nullptr,
                           FunctionSymbol::INTERNAL | FunctionSymbol::SPECIAL_RELATION);
}

std::string_view Theory::register_tc_index_alias(FunctionSymbol* base_rel) {
    if (!base_rel) throw SMTLIBException("Null base relation in transitive-closure");
    std::string key;
    if (base_rel->indices().empty() && !base_rel->is_special_relation()) {
        key = std::string(base_rel->name());
    } else {
        key = base_rel->indexed_name() + "#" + std::to_string(base_rel->id());
    }
    std::string_view sv = intern_string(key);
    tc_index_aliases_[sv] = base_rel;
    return sv;
}

FunctionSymbol* Theory::mk_transitive_closure(FunctionSymbol* base_rel) {
    if (!base_rel) throw SMTLIBException("Null base relation in transitive-closure");
    if (base_rel->num_params() != 2 ||
        !base_rel->param_sorts()[0]->real_sort()->equals_sort(base_rel->param_sorts()[1]->real_sort()) ||
        !base_rel->return_sort()->real_sort()->is_bool_sort()) {
        throw SMTLIBException("transitive-closure requires a binary Boolean relation (S S) -> Bool");
    }
    Sort* s = base_rel->param_sorts()[0]->real_sort();
    Sort* p2[2] = {s, s};
    std::string_view idx_sv;
    if (base_rel->indices().empty() && !base_rel->is_special_relation()) {
        idx_sv = intern_string(base_rel->name());
    } else {
        idx_sv = register_tc_index_alias(base_rel);
    }
    std::string_view idxs[1] = {idx_sv};
    FunctionSymbol* tc = make_fun_symbol(smtlib::TRANSITIVE_CLOSURE, idxs, p2, bool_sort_, {}, nullptr,
                                         FunctionSymbol::INTERNAL | FunctionSymbol::SPECIAL_RELATION);
    tc_base_rel_[tc] = base_rel;
    return tc;
}

FunctionSymbol* Theory::get_tc_base_relation(const FunctionSymbol* tc_fn) const noexcept {
    if (!tc_fn) return nullptr;
    auto it = tc_base_rel_.find(tc_fn);
    return (it != tc_base_rel_.end()) ? it->second : nullptr;
}

Term* Theory::promote_to_real(Term* t) {
    if (t->sort()->is_real_sort()) return t;
    if (t->is_constant() && t->sort()->is_int_sort()) {
        return constant(t->as_const()->rational(), real_sort_);
    }
    if (t->is_application() && t->as_app()->function()->name() == smtlib::MINUS &&
        t->as_app()->num_params() == 1 && t->as_app()->param(0)->is_constant() &&
        t->as_app()->param(0)->sort()->is_int_sort()) {
        return constant(t->as_app()->param(0)->as_const()->rational().negate(), real_sort_);
    }
    return term(get_to_real_fun(), t);
}

FunctionSymbol* Theory::resolve_function(std::string_view name,
                                         std::span<const std::string_view> indices,
                                         Sort* ret_sort,
                                         std::span<Sort* const> param_sorts) {
    // 1. Custom registered factory
    if (auto it = fun_factories_.find(name); it != fun_factories_.end()) {
        if (FunctionSymbol* fs = it->second(*this, name, indices, param_sorts, ret_sort)) {
            return fs;
        }
    }

    // 2. Model value (@digits)
    if (indices.empty() && param_sorts.empty() && ret_sort && is_model_value_name(name)) {
        return get_or_create_model_value(name, ret_sort);
    }

    // 3. Indexed builtins
    if (!indices.empty()) {
        if (pb::is_pb_op(name) && pb::valid_pb_signature(name, indices, param_sorts)) {
            return make_fun_symbol(name, indices, param_sorts, bool_sort_, {}, nullptr, FunctionSymbol::INTERNAL);
        }
        if (name == smtlib::DIVISIBLE && indices.size() == 1 && param_sorts.size() == 1 && param_sorts[0]->is_int_sort()) {
            return make_fun_symbol(name, indices, param_sorts, bool_sort_, {}, nullptr, FunctionSymbol::INTERNAL);
        }
        if (name == smtlib::IS && indices.size() == 1 && param_sorts.size() == 1 && param_sorts[0]->is_datatype_sort()) {
            return make_fun_symbol(name, indices, param_sorts, bool_sort_, {}, nullptr,
                                   FunctionSymbol::INTERNAL | FunctionSymbol::TESTER);
        }
        if (name == smtlib::EXTRACT && indices.size() == 2 && param_sorts.size() == 1 && param_sorts[0]->is_bitvec_sort()) {
            uint32_t hi = static_cast<uint32_t>(std::stoul(std::string(indices[0])));
            uint32_t lo = static_cast<uint32_t>(std::stoul(std::string(indices[1])));
            if (hi < lo || hi >= param_sorts[0]->bitvec_width()) {
                throw SMTLIBException("Invalid extract indices");
            }
            return make_fun_symbol(name, indices, param_sorts, get_bitvec_sort(hi - lo + 1), {}, nullptr, FunctionSymbol::INTERNAL);
        }
        if ((name == smtlib::ZERO_EXTEND || name == smtlib::SIGN_EXTEND) && indices.size() == 1 && param_sorts.size() == 1 && param_sorts[0]->is_bitvec_sort()) {
            uint32_t k = static_cast<uint32_t>(std::stoul(std::string(indices[0])));
            return make_fun_symbol(name, indices, param_sorts, get_bitvec_sort(param_sorts[0]->bitvec_width() + k), {}, nullptr, FunctionSymbol::INTERNAL);
        }
        if (name == smtlib::REPEAT && indices.size() == 1 && param_sorts.size() == 1 && param_sorts[0]->is_bitvec_sort()) {
            uint32_t k = static_cast<uint32_t>(std::stoul(std::string(indices[0])));
            return make_fun_symbol(name, indices, param_sorts, get_bitvec_sort(param_sorts[0]->bitvec_width() * k), {}, nullptr, FunctionSymbol::INTERNAL);
        }
        if ((name == smtlib::ROTATE_LEFT || name == smtlib::ROTATE_RIGHT) && indices.size() == 1 && param_sorts.size() == 1 && param_sorts[0]->is_bitvec_sort()) {
            return make_fun_symbol(name, indices, param_sorts, param_sorts[0], {}, nullptr, FunctionSymbol::INTERNAL);
        }
        if ((name == smtlib::INT_TO_BV || name == smtlib::NAT2BV || name == "int2bv") && indices.size() == 1 && param_sorts.size() == 1 && param_sorts[0]->is_int_sort()) {
            uint32_t w = static_cast<uint32_t>(std::stoul(std::string(indices[0])));
            return make_fun_symbol(name, indices, param_sorts, get_bitvec_sort(w), {}, nullptr, FunctionSymbol::INTERNAL);
        }
        if (name.size() >= 3 && name.substr(0, 2) == "bv" && indices.size() == 1 && param_sorts.empty()) {
            // (_ bvN width)
            uint32_t w = static_cast<uint32_t>(std::stoul(std::string(indices[0])));
            return make_fun_symbol(name, indices, {}, get_bitvec_sort(w), {}, nullptr, FunctionSymbol::INTERNAL);
        }
        if (name.size() >= 3 && name.substr(0, 2) == "ff" && is_decimal_digits(name.substr(2)) &&
            indices.size() == 1 && param_sorts.empty()) {
            // (_ ffK prime)
            BigInt p = parse_and_validate_ff_order(indices[0]);
            return make_fun_symbol(name, indices, {}, get_finite_field_sort(p), {}, nullptr, FunctionSymbol::INTERNAL);
        }
        // Indexed FloatingPoint constants & conversions
        if (is_fp_special_const_name(name) && indices.size() == 2 && param_sorts.empty()) {
            uint32_t eb = parse_positive_u32_index(indices[0], name, 2);
            uint32_t sb = parse_positive_u32_index(indices[1], name, 2);
            return make_fun_symbol(name, indices, {}, get_fp_sort(eb, sb), {}, nullptr, FunctionSymbol::INTERNAL);
        }
        if (name == smtlib::TO_FP && indices.size() == 2) {
            uint32_t eb = parse_positive_u32_index(indices[0], "to_fp", 2);
            uint32_t sb = parse_positive_u32_index(indices[1], "to_fp", 2);
            Sort* fp_s = get_fp_sort(eb, sb);
            if (param_sorts.size() == 1) {
                if (!param_sorts[0]->is_bitvec_sort() || param_sorts[0]->bitvec_width() != eb + sb) {
                    throw SMTLIBException("Invalid BitVec width in '(_ to_fp " + std::to_string(eb) + " " +
                                          std::to_string(sb) + ")'");
                }
                return make_fun_symbol(name, indices, param_sorts, fp_s, {}, nullptr, FunctionSymbol::INTERNAL);
            }
            if (param_sorts.size() == 2 && param_sorts[0]->is_rm_sort()) {
                Sort* p1 = param_sorts[1]->real_sort();
                if (p1->is_fp_sort() || p1->is_bitvec_sort()) {
                    return make_fun_symbol(name, indices, param_sorts, fp_s, {}, nullptr, FunctionSymbol::INTERNAL);
                }
                if (p1->is_numeric_sort()) {
                    if (!real_sort_) {
                        SortSymbol* real_sym = declare_internal_sort(smtlib::REAL, 0,
                            SortSymbol::FLAG_INTERNAL | SortSymbol::FLAG_NUMERIC | SortSymbol::FLAG_INFINITE);
                        real_sort_ = get_sort(real_sym, {}, {});
                    }
                    Sort* p2[2] = {param_sorts[0]->real_sort(), real_sort_};
                    return make_fun_symbol(name, indices, p2, fp_s, {}, nullptr, FunctionSymbol::INTERNAL);
                }
            }
            throw SMTLIBException("Invalid operand sorts in '(_ to_fp " + std::to_string(eb) + " " +
                                  std::to_string(sb) + ")'");
        }
        if (name == smtlib::TO_FP_UNSIGNED && indices.size() == 2) {
            uint32_t eb = parse_positive_u32_index(indices[0], "to_fp_unsigned", 2);
            uint32_t sb = parse_positive_u32_index(indices[1], "to_fp_unsigned", 2);
            if (param_sorts.size() != 2 || !param_sorts[0]->is_rm_sort() || !param_sorts[1]->is_bitvec_sort()) {
                throw SMTLIBException("Invalid operand sorts in 'to_fp_unsigned'");
            }
            return make_fun_symbol(name, indices, param_sorts, get_fp_sort(eb, sb), {}, nullptr, FunctionSymbol::INTERNAL);
        }
        if ((name == smtlib::FP_TO_UBV || name == smtlib::FP_TO_SBV) && indices.size() == 1) {
            uint32_t m = parse_positive_u32_index(indices[0], name, 1);
            if (param_sorts.size() != 2 || !param_sorts[0]->is_rm_sort() || !param_sorts[1]->is_fp_sort()) {
                throw SMTLIBException("Invalid operand sorts in '" + std::string(name) + "'");
            }
            return make_fun_symbol(name, indices, param_sorts, get_bitvec_sort(m), {}, nullptr, FunctionSymbol::INTERNAL);
        }
        if ((name == smtlib::DIFF || name == "@diff") && param_sorts.size() == 2) {
            return get_diff_fun(param_sorts[0]);
        }
        // Fallback indexed regex operators (when Theory is used without set_logic)
        if (name == smtlib::RE_POWER) {
            if (indices.size() != 1) {
                throw SMTLIBException("'re.^' expects exactly one numeral index");
            }
            (void)parse_positive_u32_index(indices[0], "re.^", 0);
            if (param_sorts.size() != 1 || !param_sorts[0]->is_reglan_sort()) {
                throw SMTLIBException("'re.^' expects one RegLan argument");
            }
            Sort* r = get_reglan_sort();
            Sort* p1[1] = {r};
            return make_fun_symbol(smtlib::RE_POWER, indices, p1, r, {}, nullptr, FunctionSymbol::INTERNAL);
        }
        if (name == smtlib::RE_LOOP) {
            if (indices.size() != 2) {
                throw SMTLIBException("'re.loop' expects exactly two numeral indices");
            }
            (void)parse_positive_u32_index(indices[0], "re.loop", 0);
            (void)parse_positive_u32_index(indices[1], "re.loop", 0);
            if (param_sorts.size() != 1 || !param_sorts[0]->is_reglan_sort()) {
                throw SMTLIBException("'re.loop' expects one RegLan argument");
            }
            Sort* r = get_reglan_sort();
            Sort* p1[1] = {r};
            return make_fun_symbol(smtlib::RE_LOOP, indices, p1, r, {}, nullptr, FunctionSymbol::INTERNAL);
        }
        // Special relations: (_ partial-order k), (_ linear-order k),
        // (_ piecewise-linear-order k), (_ tree-order k), (_ transitive-closure R)
        if (name == smtlib::PARTIAL_ORDER || name == smtlib::LINEAR_ORDER ||
            name == smtlib::PIECEWISE_LINEAR_ORDER || name == smtlib::TREE_ORDER) {
            if (indices.size() != 1) {
                throw SMTLIBException("'" + std::string(name) + "' expects exactly one numeral index");
            }
            (void)parse_positive_u32_index(indices[0], name, 0);
            if (param_sorts.size() != 2 || !param_sorts[0]->real_sort()->equals_sort(param_sorts[1]->real_sort())) {
                throw SMTLIBException("Special relation '" + std::string(name) + "' expects two arguments of the same sort");
            }
            if (ret_sort && !ret_sort->real_sort()->is_bool_sort()) {
                throw SMTLIBException("Special relation '" + std::string(name) + "' must have Bool return sort");
            }
            Sort* s = param_sorts[0]->real_sort();
            Sort* p2[2] = {s, s};
            return make_fun_symbol(name, indices, p2, bool_sort_, {}, nullptr,
                                   FunctionSymbol::INTERNAL | FunctionSymbol::SPECIAL_RELATION);
        }
        if (name == smtlib::TRANSITIVE_CLOSURE) {
            if (indices.size() != 1) {
                throw SMTLIBException("'transitive-closure' expects exactly one relation index");
            }
            if (param_sorts.size() != 2 || !param_sorts[0]->real_sort()->equals_sort(param_sorts[1]->real_sort())) {
                throw SMTLIBException("'transitive-closure' expects two arguments of the same sort");
            }
            if (ret_sort && !ret_sort->real_sort()->is_bool_sort()) {
                throw SMTLIBException("'transitive-closure' must have Bool return sort");
            }
            FunctionSymbol* base_rel = nullptr;
            if (auto it = tc_index_aliases_.find(indices[0]); it != tc_index_aliases_.end()) {
                base_rel = it->second;
            } else {
                base_rel = lookup_declared_fun(indices[0]);
                if (!base_rel) {
                    try {
                        base_rel = get_function_with_result(indices[0], {}, bool_sort_, param_sorts);
                    } catch (const SMTLIBException&) {
                        base_rel = nullptr;
                    }
                }
            }
            if (!base_rel) {
                throw SMTLIBException("Unknown base relation '" + std::string(indices[0]) + "' in 'transitive-closure'");
            }
            if (base_rel->num_params() != 2 ||
                !base_rel->param_sorts()[0]->real_sort()->equals_sort(param_sorts[0]->real_sort()) ||
                !base_rel->param_sorts()[1]->real_sort()->equals_sort(param_sorts[1]->real_sort()) ||
                !base_rel->return_sort()->real_sort()->is_bool_sort()) {
                throw SMTLIBException("Base relation in 'transitive-closure' must be a binary Boolean relation matching argument sorts");
            }
            return mk_transitive_closure(base_rel);
        }
        // Check parametric datatype constructor / selector
        if (ret_sort && ret_sort->is_datatype_sort()) {
            // handled below if needed
        }
    }

    // 4. Core boolean operators
    if (indices.empty()) {
        if (name == smtlib::TRUE_SYM && param_sorts.empty()) return true_term_->function();
        if (name == smtlib::FALSE_SYM && param_sorts.empty()) return false_term_->function();
        if (name == smtlib::NOT && param_sorts.size() == 1 && param_sorts[0]->is_bool_sort()) return not_fun_;
        auto all_bool = [&]() {
            for (Sort* ps : param_sorts) {
                if (!ps->is_bool_sort()) return false;
            }
            return true;
        };
        if (name == smtlib::AND && !param_sorts.empty() && all_bool()) return and_fun_;
        if (name == smtlib::OR && !param_sorts.empty() && all_bool()) return or_fun_;
        if (name == smtlib::IMPLIES && param_sorts.size() >= 2 && all_bool()) return implies_fun_;
        if (name == smtlib::XOR && param_sorts.size() >= 2 && all_bool()) return xor_fun_;
        // Unindexed special relation shorthand (e.g. (partial-order a b))
        if ((name == smtlib::PARTIAL_ORDER || name == smtlib::LINEAR_ORDER ||
             name == smtlib::PIECEWISE_LINEAR_ORDER || name == smtlib::TREE_ORDER) &&
            param_sorts.size() == 2 &&
            param_sorts[0]->real_sort()->equals_sort(param_sorts[1]->real_sort()) &&
            (!ret_sort || ret_sort->real_sort()->is_bool_sort())) {
            Sort* s = param_sorts[0]->real_sort();
            Sort* p2[2] = {s, s};
            return make_fun_symbol(name, {}, p2, bool_sort_, {}, nullptr,
                                   FunctionSymbol::INTERNAL | FunctionSymbol::SPECIAL_RELATION);
        }
        if (name == smtlib::EQUALS && param_sorts.size() >= 2) {
            Sort* s = param_sorts[0]->real_sort();
            for (Sort* ps : param_sorts) {
                if (!ps->equals_sort(s)) {
                    if (is_ira() && s->is_numeric_sort() && ps->is_numeric_sort()) {
                        s = real_sort_;
                    } else {
                        throw SMTLIBException("Sort mismatch in '='");
                    }
                }
            }
            return get_equals_fun(s);
        }
        if (name == smtlib::DISTINCT && param_sorts.size() >= 2) {
            Sort* s = param_sorts[0]->real_sort();
            for (Sort* ps : param_sorts) {
                if (!ps->equals_sort(s)) {
                    if (is_ira() && s->is_numeric_sort() && ps->is_numeric_sort()) {
                        s = real_sort_;
                    } else {
                        throw SMTLIBException("Sort mismatch in 'distinct'");
                    }
                }
            }
            return get_distinct_fun(s);
        }
        if (name == smtlib::ITE && param_sorts.size() == 3) {
            if (!param_sorts[0]->is_bool_sort()) throw SMTLIBException("Condition of ite must be Bool");
            Sort* s = param_sorts[1]->real_sort();
            if (!param_sorts[2]->equals_sort(s)) {
                if (is_ira() && s->is_numeric_sort() && param_sorts[2]->is_numeric_sort()) {
                    s = real_sort_;
                } else {
                    throw SMTLIBException("Branch sort mismatch in 'ite'");
                }
            }
            return get_ite_fun(s);
        }

        // 5. Arithmetic
        if (is_arith_poly_name(name) && !param_sorts.empty()) {
            bool has_real = false;
            bool all_int = true;
            for (Sort* ps : param_sorts) {
                if (!ps->is_numeric_sort()) {
                    all_int = false;
                    break;
                }
                if (ps->is_real_sort()) has_real = true;
                if (!ps->is_int_sort()) all_int = false;
            }
            if (has_real || all_int) {
                if (name == smtlib::DIVIDE) {
                    if (!real_sort_) throw SMTLIBException("Real division requires Real sort");
                    Sort* r2[2] = {real_sort_, real_sort_};
                    return make_fun_symbol(smtlib::DIVIDE, {}, r2, real_sort_, {}, nullptr,
                                           FunctionSymbol::INTERNAL | FunctionSymbol::LEFTASSOC);
                }
                Sort* arith_s = has_real ? real_sort_ : int_sort_;
                if (name == smtlib::MINUS && param_sorts.size() == 1) {
                    Sort* a1[1] = {arith_s};
                    return make_fun_symbol(name, {}, a1, arith_s, {}, nullptr, FunctionSymbol::INTERNAL);
                }
                if (name == smtlib::PLUS || name == smtlib::MINUS || name == smtlib::MUL) {
                    Sort* a2[2] = {arith_s, arith_s};
                    return make_fun_symbol(name, {}, a2, arith_s, {}, nullptr,
                                           FunctionSymbol::INTERNAL | FunctionSymbol::LEFTASSOC);
                }
                Sort* a2[2] = {arith_s, arith_s};
                return make_fun_symbol(name, {}, a2, bool_sort_, {}, nullptr,
                                       FunctionSymbol::INTERNAL | FunctionSymbol::CHAINABLE);
            }
        }
        if (name == smtlib::DIV && param_sorts.size() >= 2 && int_sort_) {
            for (Sort* ps : param_sorts) {
                if (!ps || !ps->real_sort()->is_int_sort()) {
                    throw SMTLIBException("Sort mismatch in 'div' (expected Int)");
                }
            }
            Sort* i2[2] = {int_sort_, int_sort_};
            return make_fun_symbol(smtlib::DIV, {}, i2, int_sort_, {}, nullptr,
                                   FunctionSymbol::INTERNAL | FunctionSymbol::LEFTASSOC);
        }
        if (name == smtlib::MOD && param_sorts.size() == 2 && int_sort_) {
            if (!param_sorts[0] || !param_sorts[1] ||
                !param_sorts[0]->real_sort()->is_int_sort() ||
                !param_sorts[1]->real_sort()->is_int_sort()) {
                throw SMTLIBException("Sort mismatch in 'mod' (expected Int)");
            }
            Sort* i2[2] = {int_sort_, int_sort_};
            return make_fun_symbol(smtlib::MOD, {}, i2, int_sort_, {}, nullptr, FunctionSymbol::INTERNAL);
        }
        if (name == smtlib::ABS && param_sorts.size() == 1) {
            if (param_sorts[0] && param_sorts[0]->real_sort()->is_real_sort() && real_sort_) {
                Sort* r1[1] = {real_sort_};
                return make_fun_symbol(smtlib::ABS, {}, r1, real_sort_, {}, nullptr, FunctionSymbol::INTERNAL);
            }
            if (param_sorts[0] && param_sorts[0]->real_sort()->is_int_sort() && int_sort_) {
                Sort* i1[1] = {int_sort_};
                return make_fun_symbol(smtlib::ABS, {}, i1, int_sort_, {}, nullptr, FunctionSymbol::INTERNAL);
            }
            throw SMTLIBException("Sort mismatch in 'abs' (expected Int or Real)");
        }
        if (name == smtlib::TO_REAL && param_sorts.size() == 1) {
            if (!param_sorts[0] || !param_sorts[0]->real_sort()->is_numeric_sort()) {
                throw SMTLIBException("Sort mismatch in 'to_real' (expected numeric)");
            }
            return get_to_real_fun();
        }
        if (name == smtlib::TO_INT && param_sorts.size() == 1) {
            if (!param_sorts[0] || !param_sorts[0]->real_sort()->is_numeric_sort()) {
                throw SMTLIBException("Sort mismatch in 'to_int' (expected numeric)");
            }
            return get_to_int_fun();
        }
        if (name == smtlib::IS_INT && param_sorts.size() == 1) {
            if (!param_sorts[0] || !param_sorts[0]->real_sort()->is_numeric_sort()) {
                throw SMTLIBException("Sort mismatch in 'is_int' (expected numeric)");
            }
            return get_is_int_fun();
        }

        // 6. Arrays
        if (name == smtlib::SELECT && param_sorts.size() == 2 && param_sorts[0]->is_array_sort()) {
            Sort* rs = param_sorts[0]->real_sort();
            Sort* dom = rs->args()[0]->real_sort();
            Sort* idx = param_sorts[1]->real_sort();
            if (!idx->equals_sort(dom)) {
                throw SMTLIBException("Array index sort mismatch in 'select'");
            }
            return get_select_fun(param_sorts[0]);
        }
        if (name == smtlib::STORE && param_sorts.size() == 3 && param_sorts[0]->is_array_sort()) {
            Sort* rs = param_sorts[0]->real_sort();
            Sort* dom = rs->args()[0]->real_sort();
            Sort* rng = rs->args()[1]->real_sort();
            Sort* idx = param_sorts[1]->real_sort();
            Sort* val = param_sorts[2]->real_sort();
            if (!idx->equals_sort(dom) || !val->equals_sort(rng)) {
                throw SMTLIBException("Array sort mismatch in 'store'");
            }
            return get_store_fun(param_sorts[0]);
        }
        if (name == smtlib::CONST_SYM && param_sorts.size() == 1 && ret_sort && ret_sort->is_array_sort()) {
            return get_const_array_fun(ret_sort);
        }
        if (name == smtlib::DIFF && param_sorts.size() == 2 && param_sorts[0]->is_array_sort()) {
            if (!param_sorts[1]->equals_sort(param_sorts[0])) {
                throw SMTLIBException("Sort mismatch in '" + std::string(name) + "'");
            }
            return get_diff_fun(param_sorts[0]);
        }

        // 7. BitVectors
        if (name == smtlib::CONCAT && param_sorts.size() == 2 && param_sorts[0]->is_bitvec_sort() && param_sorts[1]->is_bitvec_sort()) {
            uint32_t w = param_sorts[0]->bitvec_width() + param_sorts[1]->bitvec_width();
            return make_fun_symbol(name, {}, param_sorts, get_bitvec_sort(w), {}, nullptr, FunctionSymbol::INTERNAL);
        }
        if (is_bv_unary_name(name) && param_sorts.size() == 1 && param_sorts[0]->is_bitvec_sort()) {
            return make_fun_symbol(name, {}, param_sorts, param_sorts[0], {}, nullptr, FunctionSymbol::INTERNAL);
        }
        if (is_bv_bin_name(name) && param_sorts.size() >= 2 && param_sorts[0]->is_bitvec_sort()) {
            Sort* bv = param_sorts[0]->real_sort();
            for (size_t i = 1; i < param_sorts.size(); ++i) {
                if (!param_sorts[i]->equals_sort(bv)) {
                    throw SMTLIBException("BitVec sort mismatch in '" + std::string(name) + "'");
                }
            }
            uint32_t flags = FunctionSymbol::INTERNAL;
            if (name == smtlib::BVAND || name == smtlib::BVOR || name == smtlib::BVXOR ||
                name == smtlib::BVADD || name == smtlib::BVMUL) {
                flags |= FunctionSymbol::LEFTASSOC;
            }
            Sort* p2[2] = {bv, bv};
            return make_fun_symbol(name, {}, p2, bv, {}, nullptr, flags);
        }
        if (is_bv_cmp_name(name) && param_sorts.size() == 2 && param_sorts[0]->is_bitvec_sort()) {
            if (!param_sorts[1]->equals_sort(param_sorts[0])) {
                throw SMTLIBException("BitVec sort mismatch in '" + std::string(name) + "'");
            }
            return make_fun_symbol(name, {}, param_sorts, bool_sort_, {}, nullptr, FunctionSymbol::INTERNAL);
        }
        if (name == smtlib::BVCOMP && param_sorts.size() == 2 && param_sorts[0]->is_bitvec_sort()) {
            if (!param_sorts[1]->equals_sort(param_sorts[0])) {
                throw SMTLIBException("BitVec sort mismatch in '" + std::string(name) + "'");
            }
            return make_fun_symbol(name, {}, param_sorts, get_bitvec_sort(1), {}, nullptr, FunctionSymbol::INTERNAL);
        }
        if (name == smtlib::BVNEGO && param_sorts.size() == 1 && param_sorts[0]->is_bitvec_sort()) {
            return make_fun_symbol(name, {}, param_sorts, bool_sort_, {}, nullptr, FunctionSymbol::INTERNAL);
        }
        if (is_bv_overflow_bin(name) && param_sorts.size() == 2 && param_sorts[0]->is_bitvec_sort()) {
            if (!param_sorts[1]->equals_sort(param_sorts[0])) {
                throw SMTLIBException("BitVec sort mismatch in '" + std::string(name) + "'");
            }
            return make_fun_symbol(name, {}, param_sorts, bool_sort_, {}, nullptr, FunctionSymbol::INTERNAL);
        }
        if ((name == smtlib::BV2NAT || name == smtlib::UBV_TO_INT || name == smtlib::SBV_TO_INT ||
             name == "bv2int") &&
            param_sorts.size() == 1 && param_sorts[0]->is_bitvec_sort()) {
            if (!int_sort_) {
                SortSymbol* int_sym = declare_internal_sort(smtlib::INT, 0,
                    SortSymbol::FLAG_INTERNAL | SortSymbol::FLAG_NUMERIC | SortSymbol::FLAG_INFINITE);
                int_sort_ = get_sort(int_sym, {}, {});
            }
            return make_fun_symbol(name, {}, param_sorts, int_sort_, {}, nullptr, FunctionSymbol::INTERNAL);
        }
        if (name == smtlib::INTAND && param_sorts.size() >= 2 && param_sorts[0]->is_int_sort()) {
            Sort* i2[2] = {int_sort_, int_sort_};
            return make_fun_symbol(name, {}, i2, int_sort_, {}, nullptr, FunctionSymbol::INTERNAL | FunctionSymbol::LEFTASSOC);
        }
        if ((name == smtlib::INTPOW2 || name == smtlib::INTLOG2) && param_sorts.size() == 1 && param_sorts[0]->is_int_sort()) {
            return make_fun_symbol(name, {}, param_sorts, int_sort_, {}, nullptr, FunctionSymbol::INTERNAL);
        }

        // 7b. FloatingPoint
        if (param_sorts.empty()) {
            fp::RoundingMode rm_val;
            if (fp::parse_rm_name(name, rm_val) && !lookup_declared_fun(name)) {
                return rm_const(rm_val)->function();
            }
        }
        if (name == smtlib::FP && param_sorts.size() == 3 &&
            param_sorts[0]->is_bitvec_sort() && param_sorts[1]->is_bitvec_sort() && param_sorts[2]->is_bitvec_sort()) {
            uint32_t sw = param_sorts[0]->bitvec_width();
            uint32_t eb = param_sorts[1]->bitvec_width();
            uint32_t sbm1 = param_sorts[2]->bitvec_width();
            if (sw != 1 || eb < 2 || sbm1 < 1) {
                throw SMTLIBException("Invalid BitVec widths in 'fp' constructor");
            }
            return make_fun_symbol(name, {}, param_sorts, get_fp_sort(eb, sbm1 + 1), {}, nullptr, FunctionSymbol::INTERNAL);
        }
        if (is_fp_unary_name(name) && param_sorts.size() == 1 && param_sorts[0]->is_fp_sort()) {
            return make_fun_symbol(name, {}, param_sorts, param_sorts[0]->real_sort(), {}, nullptr, FunctionSymbol::INTERNAL);
        }
        if (is_fp_pred_unary_name(name) && param_sorts.size() == 1 && param_sorts[0]->is_fp_sort()) {
            return make_fun_symbol(name, {}, param_sorts, bool_sort_, {}, nullptr, FunctionSymbol::INTERNAL);
        }
        if (is_fp_unary_rm_name(name) && param_sorts.size() == 2 &&
            param_sorts[0]->is_rm_sort() && param_sorts[1]->is_fp_sort()) {
            return make_fun_symbol(name, {}, param_sorts, param_sorts[1]->real_sort(), {}, nullptr, FunctionSymbol::INTERNAL);
        }
        if (is_fp_bin_no_rm_name(name) && param_sorts.size() == 2 && param_sorts[0]->is_fp_sort()) {
            if (!param_sorts[1]->equals_sort(param_sorts[0])) {
                throw SMTLIBException("FloatingPoint sort mismatch in '" + std::string(name) + "'");
            }
            return make_fun_symbol(name, {}, param_sorts, param_sorts[0]->real_sort(), {}, nullptr, FunctionSymbol::INTERNAL);
        }
        if (is_fp_bin_rm_name(name) && param_sorts.size() == 3 &&
            param_sorts[0]->is_rm_sort() && param_sorts[1]->is_fp_sort()) {
            if (!param_sorts[2]->equals_sort(param_sorts[1])) {
                throw SMTLIBException("FloatingPoint sort mismatch in '" + std::string(name) + "'");
            }
            return make_fun_symbol(name, {}, param_sorts, param_sorts[1]->real_sort(), {}, nullptr, FunctionSymbol::INTERNAL);
        }
        if (name == smtlib::FP_FMA && param_sorts.size() == 4 &&
            param_sorts[0]->is_rm_sort() && param_sorts[1]->is_fp_sort()) {
            if (!param_sorts[2]->equals_sort(param_sorts[1]) || !param_sorts[3]->equals_sort(param_sorts[1])) {
                throw SMTLIBException("FloatingPoint sort mismatch in 'fp.fma'");
            }
            return make_fun_symbol(name, {}, param_sorts, param_sorts[1]->real_sort(), {}, nullptr, FunctionSymbol::INTERNAL);
        }
        if (is_fp_cmp_name(name) && param_sorts.size() >= 2 && param_sorts[0]->is_fp_sort()) {
            Sort* fp_s = param_sorts[0]->real_sort();
            for (size_t i = 1; i < param_sorts.size(); ++i) {
                if (!param_sorts[i]->equals_sort(fp_s)) {
                    throw SMTLIBException("FloatingPoint sort mismatch in '" + std::string(name) + "'");
                }
            }
            Sort* p2[2] = {fp_s, fp_s};
            return make_fun_symbol(name, {}, p2, bool_sort_, {}, nullptr,
                                   FunctionSymbol::INTERNAL | FunctionSymbol::CHAINABLE);
        }
        if (name == smtlib::FP_TO_REAL && param_sorts.size() == 1 && param_sorts[0]->is_fp_sort()) {
            if (!real_sort_) {
                SortSymbol* real_sym = declare_internal_sort(smtlib::REAL, 0,
                    SortSymbol::FLAG_INTERNAL | SortSymbol::FLAG_NUMERIC | SortSymbol::FLAG_INFINITE);
                real_sort_ = get_sort(real_sym, {}, {});
            }
            return make_fun_symbol(name, {}, param_sorts, real_sort_, {}, nullptr, FunctionSymbol::INTERNAL);
        }

        // 7c. Finite Fields
        if (name == smtlib::FF_NEG && param_sorts.size() == 1 && param_sorts[0]->is_finite_field_sort()) {
            Sort* ff = param_sorts[0]->real_sort();
            Sort* p1[1] = {ff};
            return make_fun_symbol(name, {}, p1, ff, {}, nullptr, FunctionSymbol::INTERNAL);
        }
        if ((name == smtlib::FF_ADD || name == smtlib::FF_MUL || name == smtlib::FF_SUB) &&
            param_sorts.size() >= 2 && param_sorts[0]->is_finite_field_sort()) {
            Sort* ff = param_sorts[0]->real_sort();
            for (Sort* ps : param_sorts) {
                if (!ps->equals_sort(ff)) {
                    throw SMTLIBException("Sort mismatch in '" + std::string(name) + "'");
                }
            }
            Sort* p2[2] = {ff, ff};
            return make_fun_symbol(name, {}, p2, ff, {}, nullptr,
                                   FunctionSymbol::INTERNAL | FunctionSymbol::LEFTASSOC);
        }
        if (name == smtlib::FF_BITSUM && !param_sorts.empty() && param_sorts[0]->is_finite_field_sort()) {
            Sort* ff = param_sorts[0]->real_sort();
            for (Sort* ps : param_sorts) {
                if (!ps->equals_sort(ff)) {
                    throw SMTLIBException("Sort mismatch in '" + std::string(name) + "'");
                }
            }
            return make_fun_symbol(name, {}, param_sorts, ff, {}, nullptr, FunctionSymbol::INTERNAL);
        }

        // 7d. Strings & Regular Languages (SMT-LIB 2.6 + legacy aliases)
        if (!lookup_declared_fun(name)) {
            auto ensure_int_sort = [&]() -> Sort* {
                if (!int_sort_) {
                    SortSymbol* int_sym = declare_internal_sort(smtlib::INT, 0,
                        SortSymbol::FLAG_INTERNAL | SortSymbol::FLAG_NUMERIC | SortSymbol::FLAG_INFINITE);
                    int_sort_ = get_sort(int_sym, {}, {});
                }
                return int_sort_;
            };
            const bool allow_nullary_or_int_str = logic_.is_string() || !has_logic_ ||
                                                  string_sort_ != nullptr || reglan_sort_ != nullptr;

            // 0-arity regex constants
            if (allow_nullary_or_int_str && param_sorts.empty() &&
                (name == smtlib::RE_NONE || name == smtlib::RE_ALL ||
                 name == smtlib::RE_ALLCHAR || name == smtlib::RE_NOSTR_LEGACY)) {
                return make_fun_symbol(name, {}, {}, get_reglan_sort(), {}, nullptr, FunctionSymbol::INTERNAL);
            }
            // Variadic left-associative string concat
            if (name == smtlib::STR_CONCAT && param_sorts.size() >= 2 && param_sorts[0]->is_string_sort()) {
                for (Sort* ps : param_sorts) {
                    if (!ps->is_string_sort()) {
                        throw SMTLIBException("Sort mismatch in 'str.++' (expected String)");
                    }
                }
                Sort* s = get_string_sort();
                Sort* s2[2] = {s, s};
                return make_fun_symbol(name, {}, s2, s, {}, nullptr,
                                       FunctionSymbol::INTERNAL | FunctionSymbol::LEFTASSOC);
            }
            // Chainable string lexicographical comparisons
            if ((name == smtlib::STR_LT || name == smtlib::STR_LEQ) &&
                param_sorts.size() >= 2 && param_sorts[0]->is_string_sort()) {
                for (Sort* ps : param_sorts) {
                    if (!ps->is_string_sort()) {
                        throw SMTLIBException("Sort mismatch in '" + std::string(name) + "' (expected String)");
                    }
                }
                Sort* s = get_string_sort();
                Sort* s2[2] = {s, s};
                return make_fun_symbol(name, {}, s2, bool_sort_, {}, nullptr,
                                       FunctionSymbol::INTERNAL | FunctionSymbol::CHAINABLE);
            }
            // Unary String -> Int
            if ((name == smtlib::STR_LEN || name == smtlib::STR_TO_CODE ||
                 name == smtlib::STR_TO_INT || name == smtlib::STR_TO_INT_LEGACY) &&
                param_sorts.size() == 1 && param_sorts[0]->is_string_sort()) {
                Sort* s1[1] = {get_string_sort()};
                return make_fun_symbol(name, {}, s1, ensure_int_sort(), {}, nullptr, FunctionSymbol::INTERNAL);
            }
            // Unary String -> Bool
            if (name == smtlib::STR_IS_DIGIT && param_sorts.size() == 1 && param_sorts[0]->is_string_sort()) {
                Sort* s1[1] = {get_string_sort()};
                return make_fun_symbol(name, {}, s1, bool_sort_, {}, nullptr, FunctionSymbol::INTERNAL);
            }
            // Unary Int -> String
            if (allow_nullary_or_int_str &&
                (name == smtlib::STR_FROM_CODE || name == smtlib::STR_FROM_INT ||
                 name == smtlib::STR_FROM_INT_LEGACY) &&
                param_sorts.size() == 1 && param_sorts[0]->is_int_sort()) {
                Sort* i1[1] = {ensure_int_sort()};
                return make_fun_symbol(name, {}, i1, get_string_sort(), {}, nullptr, FunctionSymbol::INTERNAL);
            }
            // Unary String -> RegLan
            if ((name == smtlib::STR_TO_RE || name == smtlib::STR_TO_RE_LEGACY) &&
                param_sorts.size() == 1 && param_sorts[0]->is_string_sort()) {
                Sort* s1[1] = {get_string_sort()};
                return make_fun_symbol(name, {}, s1, get_reglan_sort(), {}, nullptr, FunctionSymbol::INTERNAL);
            }
            // Binary String x Int -> String
            if (name == smtlib::STR_AT && param_sorts.size() == 2 &&
                param_sorts[0]->is_string_sort() && param_sorts[1]->is_int_sort()) {
                Sort* si[2] = {get_string_sort(), ensure_int_sort()};
                return make_fun_symbol(name, {}, si, get_string_sort(), {}, nullptr, FunctionSymbol::INTERNAL);
            }
            // Ternary String x Int x Int -> String
            if (name == smtlib::STR_SUBSTR && param_sorts.size() == 3 &&
                param_sorts[0]->is_string_sort() && param_sorts[1]->is_int_sort() && param_sorts[2]->is_int_sort()) {
                Sort* sii[3] = {get_string_sort(), ensure_int_sort(), ensure_int_sort()};
                return make_fun_symbol(name, {}, sii, get_string_sort(), {}, nullptr, FunctionSymbol::INTERNAL);
            }
            // Binary String x String -> Bool
            if ((name == smtlib::STR_PREFIXOF || name == smtlib::STR_SUFFIXOF || name == smtlib::STR_CONTAINS) &&
                param_sorts.size() == 2 && param_sorts[0]->is_string_sort() && param_sorts[1]->is_string_sort()) {
                Sort* s = get_string_sort();
                Sort* s2[2] = {s, s};
                return make_fun_symbol(name, {}, s2, bool_sort_, {}, nullptr, FunctionSymbol::INTERNAL);
            }
            // Ternary String x String x Int -> Int
            if (name == smtlib::STR_INDEXOF && param_sorts.size() == 3 &&
                param_sorts[0]->is_string_sort() && param_sorts[1]->is_string_sort() && param_sorts[2]->is_int_sort()) {
                Sort* s = get_string_sort();
                Sort* i = ensure_int_sort();
                Sort* ssi[3] = {s, s, i};
                return make_fun_symbol(name, {}, ssi, i, {}, nullptr, FunctionSymbol::INTERNAL);
            }
            // Ternary String x String x String -> String
            if ((name == smtlib::STR_REPLACE || name == smtlib::STR_REPLACE_ALL) &&
                param_sorts.size() == 3 && param_sorts[0]->is_string_sort() &&
                param_sorts[1]->is_string_sort() && param_sorts[2]->is_string_sort()) {
                Sort* s = get_string_sort();
                Sort* s3[3] = {s, s, s};
                return make_fun_symbol(name, {}, s3, s, {}, nullptr, FunctionSymbol::INTERNAL);
            }
            // Ternary String x RegLan x String -> String
            if ((name == smtlib::STR_REPLACE_RE || name == smtlib::STR_REPLACE_RE_ALL) &&
                param_sorts.size() == 3 && param_sorts[0]->is_string_sort() &&
                param_sorts[1]->is_reglan_sort() && param_sorts[2]->is_string_sort()) {
                Sort* s = get_string_sort();
                Sort* srs[3] = {s, get_reglan_sort(), s};
                return make_fun_symbol(name, {}, srs, s, {}, nullptr, FunctionSymbol::INTERNAL);
            }
            // Binary String x RegLan -> Bool
            if ((name == smtlib::STR_IN_RE || name == smtlib::STR_IN_RE_LEGACY) &&
                param_sorts.size() == 2 && param_sorts[0]->is_string_sort() && param_sorts[1]->is_reglan_sort()) {
                Sort* sr[2] = {get_string_sort(), get_reglan_sort()};
                return make_fun_symbol(name, {}, sr, bool_sort_, {}, nullptr, FunctionSymbol::INTERNAL);
            }
            // Binary String x String -> RegLan
            if (name == smtlib::RE_RANGE && param_sorts.size() == 2 &&
                param_sorts[0]->is_string_sort() && param_sorts[1]->is_string_sort()) {
                Sort* s = get_string_sort();
                Sort* s2[2] = {s, s};
                return make_fun_symbol(name, {}, s2, get_reglan_sort(), {}, nullptr, FunctionSymbol::INTERNAL);
            }
            // Unary RegLan -> RegLan
            if ((name == smtlib::RE_STAR || name == smtlib::RE_PLUS ||
                 name == smtlib::RE_OPT || name == smtlib::RE_COMP) &&
                param_sorts.size() == 1 && param_sorts[0]->is_reglan_sort()) {
                Sort* r = get_reglan_sort();
                Sort* r1[1] = {r};
                return make_fun_symbol(name, {}, r1, r, {}, nullptr, FunctionSymbol::INTERNAL);
            }
            // Variadic left-associative RegLan operators
            if ((name == smtlib::RE_CONCAT || name == smtlib::RE_UNION ||
                 name == smtlib::RE_INTER || name == smtlib::RE_DIFF) &&
                param_sorts.size() >= 2 && param_sorts[0]->is_reglan_sort()) {
                for (Sort* ps : param_sorts) {
                    if (!ps->is_reglan_sort()) {
                        throw SMTLIBException("Sort mismatch in '" + std::string(name) + "' (expected RegLan)");
                    }
                }
                Sort* r = get_reglan_sort();
                Sort* r2[2] = {r, r};
                return make_fun_symbol(name, {}, r2, r, {}, nullptr,
                                       FunctionSymbol::INTERNAL | FunctionSymbol::LEFTASSOC);
            }
            // Explicit sort-error diagnostics for known string/regex operators
            if (allow_nullary_or_int_str && is_string_or_regex_op_name(name)) {
                throw SMTLIBException("Invalid arguments/sorts for string/regex operator '" + std::string(name) + "'");
            }
        }

        // 8. User-declared function symbols
        if (FunctionSymbol* fs = lookup_declared_fun(name)) {
            if (fs->num_params() == param_sorts.size() &&
                (!ret_sort || fs->return_sort()->equals_sort(ret_sort))) {
                return fs;
            }
        }

        // 9. Parametric datatype constructor (with or without explicit (as ... (List Int)))
        if (ret_sort && ret_sort->is_datatype_sort()) {
            Sort* rs = ret_sort->real_sort();
            SortSymbol* dsym = rs->symbol();
            const auto& ctors = dsym->dt_constructors();
            for (size_t ci = 0; ci < ctors.size(); ++ci) {
                if (ctors[ci].name == name && ctors[ci].selector_sorts.size() == param_sorts.size()) {
                    return instantiate_dt_constructor(dsym, ci, rs->args());
                }
            }
        }
        // 10. Parametric datatype selector, legacy is-Ctor tester, and _size function
        if (param_sorts.size() == 1 && param_sorts[0]->is_datatype_sort()) {
            Sort* rs = param_sorts[0]->real_sort();
            SortSymbol* dsym = rs->symbol();
            const auto& ctors = dsym->dt_constructors();
            for (size_t ci = 0; ci < ctors.size(); ++ci) {
                for (size_t si = 0; si < ctors[ci].selectors.size(); ++si) {
                    if (ctors[ci].selectors[si] == name) {
                        return instantiate_dt_selector(dsym, ci, si, rs->args());
                    }
                }
            }
            if (name.starts_with("is-") && name.size() > 3) {
                std::string_view cname = name.substr(3);
                for (size_t ci = 0; ci < ctors.size(); ++ci) {
                    if (ctors[ci].name == cname) {
                        return instantiate_dt_tester(dsym, ctors[ci].name, rs);
                    }
                }
            }
            if (name == "_size") {
                if (!int_sort_) {
                    SortSymbol* int_sym = declare_internal_sort(smtlib::INT, 0,
                        SortSymbol::FLAG_INTERNAL | SortSymbol::FLAG_NUMERIC | SortSymbol::FLAG_INFINITE);
                    int_sort_ = get_sort(int_sym, {}, {});
                }
                return make_fun_symbol(name, {}, param_sorts, int_sort_, {}, nullptr,
                                       FunctionSymbol::INTERNAL | FunctionSymbol::UNINTERPRETEDINTERNAL);
            }
        }
        // 10b. Parametric datatype constructor resolved by unifying argument sorts
        if (const DTCtorRef* cref = dt_ctors_.find_ptr(name)) {
            SortSymbol* dsym = cref->dt_sym;
            const auto& c = dsym->dt_constructors()[cref->ctor_idx];
            if (c.selector_sorts.size() == param_sorts.size()) {
                std::vector<Sort*> bindings(dsym->num_params(), nullptr);
                bool ok = true;
                if (ret_sort && ret_sort->is_datatype_sort() && ret_sort->real_sort()->symbol() == dsym) {
                    auto rargs = ret_sort->real_sort()->args();
                    for (size_t i = 0; i < rargs.size() && i < bindings.size(); ++i) bindings[i] = rargs[i]->real_sort();
                }
                std::function<bool(Sort*, Sort*)> unify = [&](Sort* pat, Sort* actual) -> bool {
                    Sort* rs_act = actual->real_sort();
                    if (pat->symbol()->is_sort_variable()) {
                        uint32_t pos = pat->symbol()->sort_var_pos();
                        if (pos >= bindings.size()) return false;
                        if (!bindings[pos]) {
                            bindings[pos] = rs_act;
                            return true;
                        }
                        return bindings[pos]->equals_sort(rs_act);
                    }
                    Sort* rs_pat = pat->real_sort();
                    if (rs_pat->symbol() != rs_act->symbol() ||
                        rs_pat->num_indices() != rs_act->num_indices() ||
                        rs_pat->num_args() != rs_act->num_args()) {
                        return false;
                    }
                    for (uint32_t i = 0; i < rs_pat->num_indices(); ++i) {
                        if (rs_pat->indices()[i] != rs_act->indices()[i]) return false;
                    }
                    for (uint32_t i = 0; i < rs_pat->num_args(); ++i) {
                        if (!unify(rs_pat->args()[i], rs_act->args()[i])) return false;
                    }
                    return true;
                };
                for (size_t i = 0; i < param_sorts.size(); ++i) {
                    if (!unify(c.selector_sorts[i], param_sorts[i])) {
                        ok = false;
                        break;
                    }
                }
                for (Sort* b : bindings) {
                    if (!b) { ok = false; break; }
                }
                if (ok) {
                    return instantiate_dt_constructor(dsym, cref->ctor_idx, bindings);
                }
            }
        }
    }

    // 11. User-declared datatype constructor/selector by exact return sort even if overridden name
    if (FunctionSymbol* fs = lookup_declared_fun(name)) {
        return fs;
    }

    throw SMTLIBException("Unknown function symbol: " + std::string(name));
}

FunctionSymbol* Theory::get_function(std::string_view name, std::span<Sort* const> param_sorts) {
    return resolve_function(name, {}, nullptr, param_sorts);
}

FunctionSymbol* Theory::get_function_with_result(std::string_view name,
                                                 std::span<const std::string_view> indices,
                                                 Sort* result_sort,
                                                 std::span<Sort* const> param_sorts) {
    return resolve_function(name, indices, result_sort, param_sorts);
}

ApplicationTerm* Theory::term(FunctionSymbol* fun, std::span<Term* const> params) {
    uint32_t h = hash_terms(fun->hash_code(), params);
    auto& bucket = term_cache_[h];
    for (Term* t : bucket) {
        if (t->is_application()) {
            auto* app = t->as_app();
            if (app->function() == fun && app->num_params() == params.size()) {
                bool eq = true;
                for (size_t i = 0; i < params.size(); ++i) {
                    if (app->param(i) != params[i]) { eq = false; break; }
                }
                if (eq) return app;
            }
        }
    }
    Term** arr = alloc_term_array(params);
    auto* app = arena_.create<ApplicationTerm>(next_term_id_++, fun, std::span<Term* const>(arr, params.size()), h);
    bucket.push_back(app);
    return app;
}

ApplicationTerm* Theory::term(FunctionSymbol* fun, Term* a) {
    Term* p[1] = {a};
    return term(fun, p);
}
ApplicationTerm* Theory::term(FunctionSymbol* fun, Term* a, Term* b) {
    Term* p[2] = {a, b};
    return term(fun, p);
}
ApplicationTerm* Theory::term(FunctionSymbol* fun, Term* a, Term* b, Term* c) {
    Term* p[3] = {a, b, c};
    return term(fun, p);
}

Term* Theory::term(std::string_view name, std::span<Term* const> params) {
    return term(name, {}, nullptr, params);
}

Term* Theory::term(std::string_view name, std::span<const std::string_view> indices,
                   Sort* return_sort, std::span<Term* const> params) {
    // Handle indexed bitvector literal (_ bvN width)
    if (indices.size() == 1 && params.empty() && name.size() >= 3 && name.substr(0, 2) == "bv") {
        bool all_digits = true;
        for (size_t i = 2; i < name.size(); ++i) {
            if (!std::isdigit(static_cast<unsigned char>(name[i]))) { all_digits = false; break; }
        }
        if (all_digits) {
            uint32_t w = static_cast<uint32_t>(std::stoul(std::string(indices[0])));
            BigInt val(name.substr(2));
            return bitvec_const(val, w);
        }
    }
    // Handle indexed finite field literal (_ ffK prime)
    if (indices.size() == 1 && params.empty() && name.size() >= 3 && name.substr(0, 2) == "ff" &&
        is_decimal_digits(name.substr(2))) {
        BigInt p = parse_and_validate_ff_order(indices[0]);
        BigInt val(name.substr(2));
        return ff_const(val, p);
    }
    // Handle qualified finite field literal (as ffK (_ FiniteField prime)) / (as ff-K (_ FiniteField prime))
    if (indices.empty() && params.empty() && return_sort &&
        return_sort->real_sort()->is_finite_field_sort() &&
        name.size() >= 3 && name.substr(0, 2) == "ff") {
        std::string_view num_sv = name.substr(2);
        bool neg = false;
        if (!num_sv.empty() && num_sv[0] == '-') {
            neg = true;
            num_sv.remove_prefix(1);
        }
        if (!num_sv.empty() && is_decimal_digits(num_sv)) {
            BigInt val(num_sv);
            if (neg) val = -val;
            return ff_const(val, return_sort->real_sort()->ff_order());
        }
    }

    // Handle SMT-LIB 2.6 indexed character literal: (_ char #xH), 0 <= H <= 0x2FFFF
    if (name == "char" && indices.size() == 1 && params.empty() &&
        (!return_sort || return_sort->real_sort()->is_string_sort()) &&
        !lookup_declared_fun(name)) {
        std::string_view hx = indices[0];
        if (hx.size() < 3 || hx[0] != '#' || (hx[1] != 'x' && hx[1] != 'X')) {
            throw SMTLIBException("'(_ char ...)' expects a hexadecimal index #xH, got '" +
                                  std::string(hx) + "'");
        }
        std::string_view digits = hx.substr(2);
        uint32_t cp = 0;
        for (char c : digits) {
            int d = -1;
            if (c >= '0' && c <= '9') d = c - '0';
            else if (c >= 'a' && c <= 'f') d = 10 + (c - 'a');
            else if (c >= 'A' && c <= 'F') d = 10 + (c - 'A');
            if (d < 0) {
                throw SMTLIBException("Invalid hexadecimal digit in '(_ char " + std::string(hx) + ")'");
            }
            if (cp > (strings::kMaxCodePoint >> 4)) {
                throw SMTLIBException("Code point out of range in '(_ char " + std::string(hx) + ")'");
            }
            cp = (cp << 4) | static_cast<uint32_t>(d);
            if (cp > strings::kMaxCodePoint) {
                throw SMTLIBException("Code point out of range in '(_ char " + std::string(hx) + ")'");
            }
        }
        return string_lit(strings::to_utf8(strings::UString::from_char(cp)));
    }

    // Handle indexed FloatingPoint special literals: (_ +zero eb sb), (_ -zero eb sb),
    // (_ +oo eb sb), (_ -oo eb sb), (_ NaN eb sb)
    if (indices.size() == 2 && params.empty() && is_fp_special_const_name(name)) {
        uint32_t eb = parse_positive_u32_index(indices[0], name, 2);
        uint32_t sb = parse_positive_u32_index(indices[1], name, 2);
        if (name == smtlib::FP_POS_ZERO) return fp_pos_zero(eb, sb);
        if (name == smtlib::FP_NEG_ZERO) return fp_neg_zero(eb, sb);
        if (name == smtlib::FP_POS_INF) return fp_pos_inf(eb, sb);
        if (name == smtlib::FP_NEG_INF) return fp_neg_inf(eb, sb);
        return fp_nan(eb, sb);
    }

    // Fold concrete (fp #bS #bEEE #bMMM) directly into canonical FP ConstantTerm
    if (name == smtlib::FP && indices.empty() && !return_sort && params.size() == 3 &&
        !lookup_declared_fun(name) &&
        params[0]->is_constant() && params[1]->is_constant() && params[2]->is_constant() &&
        params[0]->sort()->is_bitvec_sort() && params[1]->sort()->is_bitvec_sort() &&
        params[2]->sort()->is_bitvec_sort()) {
        uint32_t sw = params[0]->sort()->bitvec_width();
        uint32_t eb = params[1]->sort()->bitvec_width();
        uint32_t sbm1 = params[2]->sort()->bitvec_width();
        if (sw != 1 || eb < 2 || sbm1 < 1) {
            throw SMTLIBException("Invalid BitVec widths in 'fp' constructor");
        }
        uint32_t sb = sbm1 + 1;
        BigInt bv = (params[0]->as_const()->as_bigint() << (eb + sbm1)) +
                    (params[1]->as_const()->as_bigint() << sbm1) +
                    params[2]->as_const()->as_bigint();
        return fp_const(bv, eb, sb);
    }

    // Handle datatype field update: ((_ update sel) dt new_val)
    // Desugars to (ite ((_ is c) dt) (c (sel_0 dt) ... new_val ... (sel_{m-1} dt)) dt)
    if (name == "update" && indices.size() == 1 && params.size() == 2 && !lookup_declared_fun(name)) {
        Sort* ds = params[0]->sort()->real_sort();
        if (ds->is_datatype_sort() && (!return_sort || ds->equals_sort(return_sort->real_sort()))) {
            SortSymbol* dsym = ds->symbol();
            std::string_view sel_name = indices[0];
            const auto& ctors = dsym->dt_constructors();
            for (size_t ci = 0; ci < ctors.size(); ++ci) {
                const auto& c = ctors[ci];
                for (size_t si = 0; si < c.selectors.size(); ++si) {
                    if (c.selectors[si] == sel_name) {
                        FunctionSymbol* cf = instantiate_dt_constructor(dsym, ci, ds->args());
                        Sort* expected_val_s = cf->param_sorts()[si]->real_sort();
                        Term* new_val = params[1];
                        if (is_ira() && expected_val_s->is_real_sort() && new_val->sort()->is_int_sort()) {
                            new_val = promote_to_real(new_val);
                        }
                        if (!new_val->sort()->real_sort()->equals_sort(expected_val_s)) {
                            throw SMTLIBException("Sort mismatch in '(_ update " + std::string(sel_name) + ")'");
                        }
                        std::vector<Term*> cargs;
                        cargs.reserve(c.selectors.size());
                        for (size_t k = 0; k < c.selectors.size(); ++k) {
                            if (k == si) {
                                cargs.push_back(new_val);
                            } else {
                                FunctionSymbol* sf = instantiate_dt_selector(dsym, ci, k, ds->args());
                                cargs.push_back(term(sf, params[0]));
                            }
                        }
                        Term* rebuilt = term(cf, cargs);
                        if (ctors.size() == 1) {
                            return rebuilt;
                        }
                        FunctionSymbol* tf = instantiate_dt_tester(dsym, c.name, ds);
                        return mk_ite(term(tf, params[0]), rebuilt, params[0]);
                    }
                }
            }
            throw SMTLIBException("Unknown selector in '(_ update " + std::string(sel_name) + ")'");
        }
    }

    // Accept unary (and x) / (or x) as identity for Bool arguments.
    if ((name == smtlib::AND || name == smtlib::OR) && indices.empty() && !return_sort &&
        params.size() == 1 && params[0]->sort()->real_sort()->is_bool_sort() &&
        !lookup_declared_fun(name)) {
        return params[0];
    }

    // Support variadic (3+ argument) concat by left-folding into nested binary concat
    // (matches Z3 / Bitwuzla / CVC5 and stays compatible with all downstream BV passes).
    if (name == smtlib::CONCAT && indices.empty() && !return_sort && params.size() > 2 &&
        !lookup_declared_fun(name)) {
        bool all_bv = true;
        for (Term* p : params) {
            if (!p->sort()->real_sort()->is_bitvec_sort()) { all_bv = false; break; }
        }
        if (all_bv) {
            Term* acc = params[0];
            for (size_t i = 1; i < params.size(); ++i) {
                Sort* s2[2] = {acc->sort()->real_sort(), params[i]->sort()->real_sort()};
                acc = term(get_function(smtlib::CONCAT, s2), acc, params[i]);
            }
            return acc;
        }
    }

    std::vector<Sort*> ps;
    ps.reserve(params.size());
    for (Term* p : params) ps.push_back(p->sort()->real_sort());

    FunctionSymbol* fs = resolve_function(name, indices, return_sort, ps);

    // Promote mixed Int/Real operands if needed (in IRA)
    if (params.empty()) {
        return term(fs);
    }

    std::vector<Term*> args(params.begin(), params.end());
    if (fs->is_intern()) {
        if (name == smtlib::EQUALS || name == smtlib::DISTINCT) {
            Sort* target = fs->param_sorts()[0];
            if (is_ira() && target->is_real_sort()) {
                for (Term*& a : args) {
                    if (a->sort()->is_int_sort()) a = promote_to_real(a);
                }
            }
        } else if (name == smtlib::ITE && args.size() == 3) {
            Sort* target = fs->return_sort();
            if (is_ira() && target->is_real_sort()) {
                if (args[1]->sort()->is_int_sort()) args[1] = promote_to_real(args[1]);
                if (args[2]->sort()->is_int_sort()) args[2] = promote_to_real(args[2]);
            }
        } else if (is_arith_poly_name(name)) {
            Sort* target = fs->param_sorts()[0];
            if (target->is_real_sort()) {
                for (Term*& a : args) {
                    if (a->sort()->is_int_sort()) a = promote_to_real(a);
                }
            }
        } else if (name == smtlib::TO_FP && args.size() == 2 &&
                   fs->param_sorts().size() == 2 && fs->param_sorts()[1]->is_real_sort() &&
                   args[1]->sort()->is_int_sort()) {
            args[1] = promote_to_real(args[1]);
        }
    } else if (is_ira()) {
        // User-declared/defined function taking Real parameter given Int argument
        for (size_t i = 0; i < args.size() && i < fs->num_params(); ++i) {
            if (fs->param_sorts()[i]->is_real_sort() && args[i]->sort()->is_int_sort()) {
                args[i] = promote_to_real(args[i]);
            }
        }
    }

    // Check parameter sort compatibility for non-associative / non-chainable / binary symbols
    if (fs->is_left_assoc() && args.size() > 2) {
        return term(fs, args);
    }
    if (fs->is_right_assoc() && args.size() > 2) {
        return term(fs, args);
    }
    if ((fs->is_chainable() || fs->is_pairwise()) && args.size() >= 2) {
        return term(fs, args);
    }
    if (args.size() == 1 &&
        ((name == smtlib::PLUS && args[0]->sort()->is_numeric_sort()) ||
         ((name == smtlib::AND || name == smtlib::OR) && args[0]->sort()->is_bool_sort()))) {
        return args[0];
    }
    if (args.size() != fs->num_params()) {
        throw SMTLIBException("Wrong number of arguments for function " + std::string(name) +
                              ": expected " + std::to_string(fs->num_params()) +
                              ", got " + std::to_string(args.size()));
    }
    return term(fs, args);
}

// Logical builders
Term* Theory::mk_not(Term* a) {
    if (a == true_term_) return false_term_;
    if (a == false_term_) return true_term_;
    if (a->is_application() && a->as_app()->function() == not_fun_) {
        return a->as_app()->param(0);
    }
    return term(not_fun_, a);
}

Term* Theory::mk_and(std::span<Term* const> args) {
    constexpr size_t kMaxFlatAnd = 64;
    std::vector<Term*> flat;
    flat.reserve(args.size());
    for (Term* a : args) {
        if (a == false_term_) return false_term_;
        if (a == true_term_) continue;
        if (a->is_application() && a->as_app()->function() == and_fun_ &&
            flat.size() + a->as_app()->num_params() <= kMaxFlatAnd) {
            for (Term* sub : a->as_app()->parameters()) flat.push_back(sub);
        } else {
            flat.push_back(a);
        }
    }
    if (flat.empty()) return true_term_;
    if (flat.size() == 1) return flat[0];
    return term(and_fun_, flat);
}

Term* Theory::mk_and(Term* a, Term* b) {
    Term* p[2] = {a, b};
    return mk_and(p);
}

Term* Theory::mk_or(std::span<Term* const> args) {
    constexpr size_t kMaxFlatOr = 64;
    std::vector<Term*> flat;
    flat.reserve(args.size());
    for (Term* a : args) {
        if (a == true_term_) return true_term_;
        if (a == false_term_) continue;
        if (a->is_application() && a->as_app()->function() == or_fun_ &&
            flat.size() + a->as_app()->num_params() <= kMaxFlatOr) {
            for (Term* sub : a->as_app()->parameters()) flat.push_back(sub);
        } else {
            flat.push_back(a);
        }
    }
    if (flat.empty()) return false_term_;
    if (flat.size() == 1) return flat[0];
    return term(or_fun_, flat);
}

Term* Theory::mk_or(Term* a, Term* b) {
    Term* p[2] = {a, b};
    return mk_or(p);
}

Term* Theory::mk_implies(std::span<Term* const> args) {
    if (args.empty()) return true_term_;
    if (args.size() == 1) return args[0];
    return term(implies_fun_, args);
}

Term* Theory::mk_implies(Term* a, Term* b) {
    if (a == false_term_ || b == true_term_) return true_term_;
    if (a == true_term_) return b;
    if (b == false_term_) return mk_not(a);
    return term(implies_fun_, a, b);
}

Term* Theory::mk_xor(std::span<Term* const> args) {
    if (args.size() == 1) return args[0];
    return term(xor_fun_, args);
}

Term* Theory::mk_xor(Term* a, Term* b) {
    if (a == b) return false_term_;
    if (a == false_term_) return b;
    if (b == false_term_) return a;
    if (a == true_term_) return mk_not(b);
    if (b == true_term_) return mk_not(a);
    return term(xor_fun_, a, b);
}

Term* Theory::mk_eq(Term* a, Term* b) {
    if (a == b) return true_term_;
    Sort* s = a->sort()->real_sort();
    if (!b->sort()->equals_sort(s)) {
        if (is_ira() && s->is_numeric_sort() && b->sort()->is_numeric_sort()) {
            a = promote_to_real(a);
            b = promote_to_real(b);
            s = real_sort_;
        }
    }
    return term(get_equals_fun(s), a, b);
}

Term* Theory::mk_distinct(std::span<Term* const> args) {
    if (args.size() < 2) return true_term_;
    Sort* s = args[0]->sort()->real_sort();
    return term(get_distinct_fun(s), args);
}

Term* Theory::mk_ite(Term* cond, Term* t, Term* e) {
    if (cond == true_term_) return t;
    if (cond == false_term_) return e;
    if (t == e) return t;
    Sort* s = t->sort()->real_sort();
    if (!e->sort()->equals_sort(s) && is_ira() && s->is_numeric_sort() && e->sort()->is_numeric_sort()) {
        t = promote_to_real(t);
        e = promote_to_real(e);
        s = real_sort_;
    }
    return term(get_ite_fun(s), cond, t, e);
}

// Constants
ConstantTerm* Theory::numeral(const BigInt& val, Sort* sort) {
    Sort* default_num =
        (has_logic_ && logic_.is_has_reals() && !logic_.is_has_integers() && real_sort_)
            ? real_sort_
            : (int_sort_ ? int_sort_ : real_sort_);
    Sort* s = sort ? sort->real_sort() : default_num;
    if (!s) throw SMTLIBException("No numeric sort declared");
    Rational r = Rational::value_of(val);
    uint32_t h = hash_utils::hash_jenkins_pair(r.hash_code(), s->hash_code() ^ 0x1111u);
    auto& bucket = term_cache_[h];
    for (Term* t : bucket) {
        if (t->is_constant()) {
            auto* c = t->as_const();
            if (c->const_kind() == ConstantKind::Numeral && c->sort() == s && c->rational() == r) {
                return c;
            }
        }
    }
    std::string_view raw = intern_string(val.to_string());
    const_pool_.emplace_back(next_term_id_++, ConstantKind::Numeral, std::move(r), raw, s, h);
    ConstantTerm* c = &const_pool_.back();
    bucket.push_back(c);
    return c;
}

ConstantTerm* Theory::numeral(int64_t val, Sort* sort) {
    Sort* default_num =
        (has_logic_ && logic_.is_has_reals() && !logic_.is_has_integers() && real_sort_)
            ? real_sort_
            : (int_sort_ ? int_sort_ : real_sort_);
    Sort* s = sort ? sort->real_sort() : default_num;
    if (!s) throw SMTLIBException("No numeric sort declared");
    Rational r = Rational::value_of(val, 1);
    uint32_t h = hash_utils::hash_jenkins_pair(r.hash_code(), s->hash_code() ^ 0x1111u);
    auto& bucket = term_cache_[h];
    for (Term* t : bucket) {
        if (t->is_constant()) {
            auto* c = t->as_const();
            if (c->const_kind() == ConstantKind::Numeral && c->sort() == s && c->rational() == r) {
                return c;
            }
        }
    }
    std::string_view raw = intern_string(std::to_string(val));
    const_pool_.emplace_back(next_term_id_++, ConstantKind::Numeral, std::move(r), raw, s, h);
    ConstantTerm* c = &const_pool_.back();
    bucket.push_back(c);
    return c;
}

ConstantTerm* Theory::numeral(std::string_view val, Sort* sort) {
    return numeral(BigInt(val), sort);
}

ConstantTerm* Theory::decimal(std::string_view val) {
    if (!real_sort_) throw SMTLIBException("Real sort not declared");
    Rational r = Rational::from_decimal_string(val);
    std::string_view raw = intern_string(val);
    uint32_t h = hash_utils::hash_jenkins_pair(r.hash_code(), real_sort_->hash_code() ^ 0x2222u);
    auto& bucket = term_cache_[h];
    for (Term* t : bucket) {
        if (t->is_constant()) {
            auto* c = t->as_const();
            if (c->const_kind() == ConstantKind::Decimal && c->sort() == real_sort_ &&
                c->rational() == r && c->raw_string() == raw) {
                return c;
            }
        }
    }
    const_pool_.emplace_back(next_term_id_++, ConstantKind::Decimal, std::move(r), raw, real_sort_, h);
    ConstantTerm* c = &const_pool_.back();
    bucket.push_back(c);
    return c;
}

ConstantTerm* Theory::constant(const Rational& val, Sort* sort) {
    if (!val.is_rational()) {
        throw SMTLIBException("Cannot create constant term from infinite/NaN rational");
    }
    Sort* s = sort->real_sort();
    if (!s->is_numeric_sort()) {
        throw SMTLIBException("Rational constant requires numeric sort");
    }
    if (s->is_int_sort() && !val.is_integral()) {
        throw SMTLIBException("Non-integral rational cannot have sort Int");
    }
    uint32_t h = hash_utils::hash_jenkins_pair(val.hash_code(), s->hash_code() ^ 0x3333u);
    auto& bucket = term_cache_[h];
    for (Term* t : bucket) {
        if (t->is_constant()) {
            auto* c = t->as_const();
            if (c->const_kind() == ConstantKind::RationalVal && c->sort() == s && c->rational() == val) {
                return c;
            }
        }
    }
    const_pool_.emplace_back(next_term_id_++, ConstantKind::RationalVal, val, std::string_view{}, s, h);
    ConstantTerm* c = &const_pool_.back();
    bucket.push_back(c);
    return c;
}

ConstantTerm* Theory::bitvec_const(const BigInt& val, uint32_t width) {
    Sort* s = get_bitvec_sort(width);
    BigInt norm;
    mpz_fdiv_r_2exp(norm.raw(), val.raw(), static_cast<mp_bitcnt_t>(width));
    Rational r = Rational::value_of(norm);
    uint32_t h = hash_utils::hash_jenkins_pair(r.hash_code(), s->hash_code() ^ 0x4444u);
    auto& bucket = term_cache_[h];
    for (Term* t : bucket) {
        if (t->is_constant()) {
            auto* c = t->as_const();
            if (c->const_kind() == ConstantKind::BitVec && c->sort() == s && c->rational() == r) {
                return c;
            }
        }
    }
    std::string_view raw = intern_string(norm.to_string());
    const_pool_.emplace_back(next_term_id_++, ConstantKind::BitVec, std::move(r), raw, s, h);
    ConstantTerm* c = &const_pool_.back();
    bucket.push_back(c);
    return c;
}

BigInt Theory::canonicalize_fp_ieee_bv(const BigInt& bv, uint32_t eb, uint32_t sb) {
    uint32_t total = eb + sb;
    uint32_t sbm1 = sb - 1;
    BigInt masked;
    mpz_fdiv_r_2exp(masked.raw(), bv.raw(), static_cast<mp_bitcnt_t>(total));
    BigInt exp_mask = BigInt::pow2(eb) - BigInt(1);
    BigInt sig_mask = BigInt::pow2(sbm1) - BigInt(1);
    BigInt exp_bits = (masked >> sbm1) & exp_mask;
    BigInt sig_bits = masked & sig_mask;
    if (exp_bits == exp_mask && !sig_bits.is_zero()) {
        // Canonical quiet NaN matching SymFPU / Bitwuzla: sign=0, exp=1..1, sig=10..0
        return (exp_mask << sbm1) | BigInt::pow2(sbm1 - 1);
    }
    return masked;
}

ConstantTerm* Theory::fp_const(const BigInt& ieee_bv, uint32_t eb, uint32_t sb) {
    Sort* s = get_fp_sort(eb, sb);
    BigInt norm = canonicalize_fp_ieee_bv(ieee_bv, eb, sb);
    Rational r = Rational::value_of(norm);
    uint32_t h = hash_utils::hash_jenkins_pair(r.hash_code(), s->hash_code() ^ 0x4f50u);
    auto& bucket = term_cache_[h];
    for (Term* t : bucket) {
        if (t->is_constant()) {
            auto* c = t->as_const();
            if (c->const_kind() == ConstantKind::FloatingPoint && c->sort() == s && c->rational() == r) {
                return c;
            }
        }
    }
    std::string_view raw = intern_string(norm.to_string());
    const_pool_.emplace_back(next_term_id_++, ConstantKind::FloatingPoint, std::move(r), raw, s, h);
    ConstantTerm* c = &const_pool_.back();
    bucket.push_back(c);
    return c;
}

ConstantTerm* Theory::fp_pos_zero(uint32_t eb, uint32_t sb) {
    return fp_const(BigInt(0), eb, sb);
}

ConstantTerm* Theory::fp_neg_zero(uint32_t eb, uint32_t sb) {
    return fp_const(BigInt::pow2(eb + sb - 1), eb, sb);
}

ConstantTerm* Theory::fp_pos_inf(uint32_t eb, uint32_t sb) {
    BigInt exp_ones = BigInt::pow2(eb) - BigInt(1);
    return fp_const(exp_ones << (sb - 1), eb, sb);
}

ConstantTerm* Theory::fp_neg_inf(uint32_t eb, uint32_t sb) {
    BigInt exp_ones = BigInt::pow2(eb) - BigInt(1);
    return fp_const(BigInt::pow2(eb + sb - 1) | (exp_ones << (sb - 1)), eb, sb);
}

ConstantTerm* Theory::fp_nan(uint32_t eb, uint32_t sb) {
    BigInt exp_ones = BigInt::pow2(eb) - BigInt(1);
    return fp_const((exp_ones << (sb - 1)) | BigInt::pow2(sb - 2), eb, sb);
}

ApplicationTerm* Theory::rm_const(fp::RoundingMode rm) {
    (void)get_rm_sort();
    switch (rm) {
        case fp::RoundingMode::RNE: return rm_rne_term_;
        case fp::RoundingMode::RNA: return rm_rna_term_;
        case fp::RoundingMode::RTP: return rm_rtp_term_;
        case fp::RoundingMode::RTN: return rm_rtn_term_;
        case fp::RoundingMode::RTZ: return rm_rtz_term_;
        default: return rm_rne_term_;
    }
}

bool Theory::is_rm_const(const Term* t, fp::RoundingMode* out) noexcept {
    if (!t || !t->is_application()) return false;
    const auto* app = t->as_app();
    if (app->num_params() != 0 || !app->function()->is_intern() || !t->sort()->is_rm_sort()) {
        return false;
    }
    fp::RoundingMode rm;
    if (!fp::parse_rm_name(app->function()->name(), rm)) return false;
    if (out) *out = rm;
    return true;
}

ConstantTerm* Theory::ff_const(const BigInt& val, const BigInt& order) {
    Sort* s = get_finite_field_sort(order);
    BigInt norm = BigInt::smt_mod(val, order);
    Rational r = Rational::value_of(norm);
    uint32_t h = hash_utils::hash_jenkins_pair(r.hash_code(), s->hash_code() ^ 0x6666u);
    auto& bucket = term_cache_[h];
    for (Term* t : bucket) {
        if (t->is_constant()) {
            auto* c = t->as_const();
            if (c->const_kind() == ConstantKind::FiniteField && c->sort() == s && c->rational() == r) {
                return c;
            }
        }
    }
    std::string_view raw = intern_string(norm.to_string());
    const_pool_.emplace_back(next_term_id_++, ConstantKind::FiniteField, std::move(r), raw, s, h);
    ConstantTerm* c = &const_pool_.back();
    bucket.push_back(c);
    return c;
}

ConstantTerm* Theory::binary(std::string_view bin_str) {
    std::string_view bits = bin_str;
    if (bits.starts_with("#b") || bits.starts_with("#B")) bits.remove_prefix(2);
    uint32_t width = static_cast<uint32_t>(bits.size());
    BigInt val(bits, 2);
    return bitvec_const(val, width);
}

ConstantTerm* Theory::hexadecimal(std::string_view hex_str) {
    std::string_view hex = hex_str;
    if (hex.starts_with("#x") || hex.starts_with("#X")) hex.remove_prefix(2);
    uint32_t width = static_cast<uint32_t>(hex.size()) * 4u;
    BigInt val(hex, 16);
    return bitvec_const(val, width);
}

ConstantTerm* Theory::string_lit(std::string_view content) {
    Sort* s = get_string_sort();
    std::string_view raw = intern_string(content);
    uint32_t h = hash_utils::hash_jenkins_pair(hash_utils::hash_string(raw), s->hash_code() ^ 0x5555u);
    auto& bucket = term_cache_[h];
    for (Term* t : bucket) {
        if (t->is_constant()) {
            auto* c = t->as_const();
            if (c->const_kind() == ConstantKind::String && c->raw_string() == raw) {
                return c;
            }
        }
    }
    const_pool_.emplace_back(next_term_id_++, ConstantKind::String, Rational::zero(), raw, s, h);
    ConstantTerm* c = &const_pool_.back();
    bucket.push_back(c);
    return c;
}

ConstantTerm* Theory::string_lit_from_smtlib(std::string_view smtlib_raw) {
    strings::UString u = strings::decode_smtlib_string(smtlib_raw);
    return string_lit(strings::to_utf8(u));
}

TermVariable* Theory::create_term_variable(std::string_view name, Sort* sort) {
    std::string_view iname = intern_string(name);
    Sort* rs = sort->real_sort();
    uint32_t h = hash_utils::hash_jenkins_pair(hash_utils::hash_string(iname), rs->hash_code() ^ 0x6666u);
    auto& bucket = tv_cache_[h];
    for (TermVariable* tv : bucket) {
        if (tv->name() == iname && tv->sort() == rs) return tv;
    }
    auto* tv = arena_.create<TermVariable>(next_term_id_++, iname, rs, h);
    bucket.push_back(tv);
    return tv;
}

TermVariable* Theory::create_fresh_term_variable(std::string_view prefix, Sort* sort) {
    std::string name = std::string(prefix) + "." + std::to_string(next_fresh_var_id_++);
    return create_term_variable(name, sort);
}

LetTerm* Theory::let(std::span<TermVariable* const> vars, std::span<Term* const> values, Term* body) {
    if (vars.size() != values.size()) throw SMTLIBException("let vars/values size mismatch");
    uint32_t h = hash_terms(hash_utils::hash_jenkins(body->hash_code(), 0x7777u), values);
    for (TermVariable* v : vars) h = hash_utils::hash_jenkins(h, v->hash_code());
    auto& bucket = let_cache_[h];
    for (LetTerm* lt : bucket) {
        if (lt->subterm() == body && lt->variables().size() == vars.size()) {
            bool eq = true;
            for (size_t i = 0; i < vars.size(); ++i) {
                if (lt->variables()[i] != vars[i] || lt->values()[i] != values[i]) { eq = false; break; }
            }
            if (eq) return lt;
        }
    }
    TermVariable** varr = alloc_var_array(vars);
    Term** tarr = alloc_term_array(values);
    auto* lt = arena_.create<LetTerm>(next_term_id_++,
                                      std::span<TermVariable* const>(varr, vars.size()),
                                      std::span<Term* const>(tarr, values.size()),
                                      body, h);
    bucket.push_back(lt);
    return lt;
}

QuantifiedFormula* Theory::quantified_formula(int quant, std::span<TermVariable* const> vars, Term* body) {
    if (!body->sort()->is_bool_sort()) throw SMTLIBException("Quantifier body must have sort Bool");
    uint32_t h = hash_utils::hash_jenkins_pair(static_cast<uint32_t>(quant), body->hash_code() ^ 0x8888u);
    for (TermVariable* v : vars) h = hash_utils::hash_jenkins(h, v->hash_code());
    auto& bucket = term_cache_[h];
    for (Term* t : bucket) {
        if (t->is_quantified()) {
            auto* q = t->as_quant();
            if (q->quantifier() == quant && q->subformula() == body && q->variables().size() == vars.size()) {
                bool eq = true;
                for (size_t i = 0; i < vars.size(); ++i) {
                    if (q->variables()[i] != vars[i]) { eq = false; break; }
                }
                if (eq) return q;
            }
        }
    }
    TermVariable** varr = alloc_var_array(vars);
    auto* q = arena_.create<QuantifiedFormula>(next_term_id_++, quant,
                                               std::span<TermVariable* const>(varr, vars.size()),
                                               body, bool_sort_, h);
    bucket.push_back(q);
    return q;
}

QuantifiedFormula* Theory::forall(std::span<TermVariable* const> vars, Term* body) {
    return quantified_formula(QuantifiedFormula::FORALL, vars, body);
}

QuantifiedFormula* Theory::exists(std::span<TermVariable* const> vars, Term* body) {
    return quantified_formula(QuantifiedFormula::EXISTS, vars, body);
}

AnnotatedTerm* Theory::annotated_term(std::span<const Annotation> annots, Term* subterm) {
    uint32_t h = hash_utils::hash_jenkins_pair(subterm->hash_code(), 0x9999u);
    std::vector<Annotation> copy(annots.begin(), annots.end());
    for (auto& a : copy) {
        a.key = intern_string(a.key);
        h = hash_utils::hash_jenkins(h, hash_utils::hash_string(a.key));
    }
    annot_vec_pool_.push_back(std::move(copy));
    const auto& stored = annot_vec_pool_.back();
    annot_pool_.emplace_back(next_term_id_++, std::span<const Annotation>(stored.data(), stored.size()), subterm, h);
    return &annot_pool_.back();
}

LambdaTerm* Theory::lambda(std::span<TermVariable* const> vars, Term* body) {
    if (vars.empty()) throw SMTLIBException("lambda requires at least one bound variable");
    // Helix arrays are unary: a multi-variable lambda is curried into nested single-variable
    // lambdas, i.e. (lambda ((x A) (y B)) b) : (Array A (Array B S)).
    if (vars.size() > 1) {
        body = lambda(vars.subspan(1), body);
        vars = vars.subspan(0, 1);
    }
    Sort* s = get_array_sort(vars[0]->sort(), body->sort());
    uint32_t h = hash_utils::hash_jenkins_pair(body->hash_code(), 0xaaaau);
    for (TermVariable* v : vars) h = hash_utils::hash_jenkins(h, v->hash_code());
    TermVariable** varr = alloc_var_array(vars);
    return arena_.create<LambdaTerm>(next_term_id_++, std::span<TermVariable* const>(varr, vars.size()), body, s, h);
}

MatchTerm* Theory::match(Term* data_term, std::span<const MatchTerm::Case> cases) {
    if (cases.empty()) throw SMTLIBException("match requires at least one case");
    Sort* s = cases[0].body->sort();
    uint32_t h = hash_utils::hash_jenkins_pair(data_term->hash_code(), 0xbbbbu);
    std::vector<MatchTerm::Case> copy(cases.begin(), cases.end());
    for (const auto& c : copy) {
        h = hash_utils::hash_jenkins(h, c.body->hash_code());
    }
    match_case_pool_.push_back(std::move(copy));
    const auto& stored = match_case_pool_.back();
    match_pool_.emplace_back(next_term_id_++, data_term, std::span<const MatchTerm::Case>(stored.data(), stored.size()), s, h);
    return &match_pool_.back();
}

bool Theory::is_neg_constant(const Term* t) noexcept {
    if (t->is_constant()) return t->as_const()->rational().is_negative();
    if (t->is_application() && t->as_app()->function()->name() == smtlib::MINUS &&
        t->as_app()->num_params() == 1 && t->as_app()->param(0)->is_constant()) {
        return true;
    }
    return false;
}

void Theory::declare_proof_symbols() {
    // Registered dynamically by proof rules / proof checker
}

namespace {

using ConstVarEnv = std::unordered_map<const TermVariable*, Rational>;

bool eval_numeric_constant_term(const Term* t, Rational& out, const ConstVarEnv* env = nullptr) {
    if (!t) return false;
    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (t->is_constant() && t->sort()->is_numeric_sort()) {
        out = t->as_const()->rational();
        return true;
    }
    if (t->is_variable() && env) {
        auto it = env->find(t->as_var());
        if (it != env->end()) {
            out = it->second;
            return true;
        }
        return false;
    }
    if (t->is_application()) {
        const ApplicationTerm* a = t->as_app();
        std::string_view n = a->function()->name();
        if (n == smtlib::MINUS && a->num_params() == 1) {
            Rational v;
            if (!eval_numeric_constant_term(a->param(0), v, env)) return false;
            out = -v;
            return true;
        }
        if (n == smtlib::PLUS && a->num_params() >= 2) {
            Rational acc = Rational::zero();
            for (Term* p : a->parameters()) {
                Rational v;
                if (!eval_numeric_constant_term(p, v, env)) return false;
                acc = acc.add(v);
            }
            out = acc;
            return true;
        }
        if (n == smtlib::MINUS && a->num_params() >= 2) {
            Rational acc;
            if (!eval_numeric_constant_term(a->param(0), acc, env)) return false;
            for (uint32_t i = 1; i < a->num_params(); ++i) {
                Rational v;
                if (!eval_numeric_constant_term(a->param(i), v, env)) return false;
                acc = acc.sub(v);
            }
            out = acc;
            return true;
        }
        if (n == smtlib::MUL && a->num_params() >= 2) {
            Rational acc = Rational::one();
            for (Term* p : a->parameters()) {
                Rational v;
                if (!eval_numeric_constant_term(p, v, env)) return false;
                acc = acc.mul(v);
            }
            out = acc;
            return true;
        }
        if (n == smtlib::DIVIDE && a->num_params() == 2) {
            Rational l, r;
            if (!eval_numeric_constant_term(a->param(0), l, env) ||
                !eval_numeric_constant_term(a->param(1), r, env) || r.is_zero()) return false;
            out = l / r;
            return true;
        }
        if (n == smtlib::TO_REAL && a->num_params() == 1) {
            return eval_numeric_constant_term(a->param(0), out, env);
        }
        if (n == smtlib::ABS && a->num_params() == 1 && !a->function()->is_uninterpreted()) {
            Rational v;
            if (!eval_numeric_constant_term(a->param(0), v, env)) return false;
            out = v.abs();
            return true;
        }
        if (n == smtlib::TO_INT && a->num_params() == 1 && !a->function()->is_uninterpreted()) {
            Rational v;
            if (!eval_numeric_constant_term(a->param(0), v, env)) return false;
            out = v.floor();
            return true;
        }
        if (n == smtlib::DIV && a->num_params() >= 2 && !a->function()->is_uninterpreted()) {
            Rational acc;
            if (!eval_numeric_constant_term(a->param(0), acc, env) || !acc.is_integral()) return false;
            BigInt q = acc.numerator();
            for (uint32_t i = 1; i < a->num_params(); ++i) {
                Rational d;
                if (!eval_numeric_constant_term(a->param(i), d, env) || !d.is_integral() || d.is_zero()) {
                    return false;
                }
                q = BigInt::smt_div(q, d.numerator());
            }
            out = Rational::value_of(q, BigInt(1));
            return true;
        }
        if (n == smtlib::MOD && a->num_params() == 2 && !a->function()->is_uninterpreted()) {
            Rational l, r;
            if (!eval_numeric_constant_term(a->param(0), l, env) || !l.is_integral() ||
                !eval_numeric_constant_term(a->param(1), r, env) || !r.is_integral() || r.is_zero()) {
                return false;
            }
            out = Rational::value_of(BigInt::smt_mod(l.numerator(), r.numerator()), BigInt(1));
            return true;
        }
    }
    return false;
}

bool is_numeric_constant_term(const Term* t, const ConstVarEnv* env = nullptr) {
    Rational v;
    return eval_numeric_constant_term(t, v, env);
}

bool collect_dl_linear(const Term* t, const Rational& scale,
                       std::unordered_map<const Term*, Rational>& coeffs, bool& saw_unsupported,
                       const ConstVarEnv* env = nullptr) {
    if (!t) return false;
    while (t->is_annotated()) t = t->as_annot()->subterm();
    if (t->is_constant()) return true;
    if (t->is_variable() && env && env->count(t->as_var())) return true;
    if (t->is_application()) {
        const ApplicationTerm* a = t->as_app();
        std::string_view n = a->function()->name();
        if (a->function()->is_intern()) {
            if (n == smtlib::PLUS) {
                for (Term* p : a->parameters()) {
                    if (!collect_dl_linear(p, scale, coeffs, saw_unsupported, env)) return false;
                }
                return true;
            }
            if (n == smtlib::MINUS) {
                if (a->num_params() == 1) {
                    return collect_dl_linear(a->param(0), -scale, coeffs, saw_unsupported, env);
                }
                if (a->num_params() >= 2) {
                    if (!collect_dl_linear(a->param(0), scale, coeffs, saw_unsupported, env)) return false;
                    for (uint32_t i = 1; i < a->num_params(); ++i) {
                        if (!collect_dl_linear(a->param(i), -scale, coeffs, saw_unsupported, env)) return false;
                    }
                    return true;
                }
            }
            if (n == smtlib::MUL) {
                Rational c = Rational::one();
                const Term* nonconst = nullptr;
                for (Term* p : a->parameters()) {
                    Rational v;
                    if (eval_numeric_constant_term(p, v, env)) {
                        c = c.mul(v);
                    } else if (!nonconst) {
                        nonconst = p;
                    } else {
                        saw_unsupported = true;
                        return false;
                    }
                }
                if (!nonconst) return true;
                return collect_dl_linear(nonconst, scale * c, coeffs, saw_unsupported, env);
            }
            if (n == smtlib::TO_REAL && a->num_params() == 1) {
                return collect_dl_linear(a->param(0), scale, coeffs, saw_unsupported, env);
            }
            if (n == smtlib::ITE || n == smtlib::DIV || n == smtlib::MOD ||
                n == smtlib::ABS || n == smtlib::DIVIDE) {
                Rational v;
                if (eval_numeric_constant_term(t, v, env)) return true;
                if (n == smtlib::ITE) {
                    // Atomic ITE term in DL comparison
                    coeffs[t] = coeffs[t].add(scale);
                    return true;
                }
                saw_unsupported = true;
                return false;
            }
        }
    }
    coeffs[t] = coeffs[t].add(scale);
    return true;
}

void check_dl_atom(const Term* lhs, const Term* rhs, std::string_view logic_name, std::string_view op,
                   const ConstVarEnv* env = nullptr) {
    std::unordered_map<const Term*, Rational> coeffs;
    bool unsupported = false;
    if (!collect_dl_linear(lhs, Rational::one(), coeffs, unsupported, env) ||
        !collect_dl_linear(rhs, -Rational::one(), coeffs, unsupported, env)) {
        throw SMTLIBException("Expression in '" + std::string(op) + "' violates difference logic " +
                              std::string(logic_name));
    }
    int pos_cnt = 0, neg_cnt = 0;
    for (const auto& [t, c] : coeffs) {
        if (c.is_zero()) continue;
        if (c == Rational::one()) ++pos_cnt;
        else if (c == -Rational::one()) ++neg_cnt;
        else {
            throw SMTLIBException("Non-unit coefficient in '" + std::string(op) +
                                  "' violates difference logic " + std::string(logic_name));
        }
    }
    if (pos_cnt > 1 || neg_cnt > 1) {
        throw SMTLIBException("Constraint in '" + std::string(op) +
                              "' is not of difference-logic form (x - y op c) in logic " +
                              std::string(logic_name));
    }
}

void validate_sort_impl(const Logics& l, Sort* s, std::string_view context,
                        const std::unordered_set<std::string_view>* allowed_dt_names,
                        const std::unordered_set<const Sort*>* allowed_sort_vars,
                        std::unordered_set<const Sort*>& seen) {
    if (!s) return;
    if (allowed_sort_vars && allowed_sort_vars->count(s)) return;
    if (s->symbol()->is_sort_variable()) return;
    s = s->real_sort();
    if (!seen.insert(s).second) return;

    std::string_view sname = s->name();
    if (sname == "String" || sname == "RegLan") {
        if (!l.is_string()) {
            throw SMTLIBException("Sort '" + s->to_string() + "' is not allowed in logic " +
                                  l.name() + " (" + std::string(context) + ")");
        }
        return;
    }
    if (s->is_fp_sort() || s->is_rm_sort()) {
        if (!l.is_floating_point()) {
            throw SMTLIBException("FloatingPoint sort '" + s->to_string() + "' is not allowed in logic " +
                                  l.name() + " (" + std::string(context) + ")");
        }
        return;
    }
    if (allowed_dt_names && allowed_dt_names->count(sname)) {
        for (Sort* a : s->args()) {
            validate_sort_impl(l, a, context, allowed_dt_names, allowed_sort_vars, seen);
        }
        return;
    }

    if (s->is_bool_sort() && s->symbol()->is_internal()) return;
    if (s->is_int_sort() && s->symbol()->is_internal()) {
        if (!l.is_has_integers() && !l.is_string()) {
            throw SMTLIBException("Sort 'Int' is not allowed in logic " + l.name() +
                                  " (" + std::string(context) + ")");
        }
        return;
    }
    if (s->is_real_sort() && s->symbol()->is_internal()) {
        if (!l.is_has_reals()) {
            throw SMTLIBException("Sort 'Real' is not allowed in logic " + l.name() +
                                  " (" + std::string(context) + ")");
        }
        return;
    }
    if (s->is_array_sort()) {
        if (!l.is_array()) {
            throw SMTLIBException("Array sort '" + s->to_string() + "' is not allowed in logic " + l.name() +
                                  " (" + std::string(context) + ")");
        }
        for (Sort* a : s->args()) {
            validate_sort_impl(l, a, context, allowed_dt_names, allowed_sort_vars, seen);
        }
        return;
    }
    if (s->is_bitvec_sort()) {
        if (!l.is_bit_vector() && !l.is_floating_point()) {
            throw SMTLIBException("BitVec sort '" + s->to_string() + "' is not allowed in logic " + l.name() +
                                  " (" + std::string(context) + ")");
        }
        return;
    }
    if (s->is_finite_field_sort()) {
        if (!l.is_finite_field()) {
            throw SMTLIBException("FiniteField sort '" + s->to_string() + "' is not allowed in logic " + l.name() +
                                  " (" + std::string(context) + ")");
        }
        return;
    }
    if (s->is_datatype_sort()) {
        if (!l.is_datatype()) {
            throw SMTLIBException("Datatype sort '" + s->to_string() + "' is not allowed in logic " + l.name() +
                                  " (" + std::string(context) + ")");
        }
        for (Sort* a : s->args()) {
            validate_sort_impl(l, a, context, allowed_dt_names, allowed_sort_vars, seen);
        }
        return;
    }
    // Uninterpreted / parametric sort
    if (s->num_args() > 0 && !l.is_uf()) {
        throw SMTLIBException("Parametric sort '" + s->to_string() + "' is not allowed in logic " + l.name() +
                              " (" + std::string(context) + ")");
    }
    if (s->num_args() == 0 && !l.is_uf() && !l.is_array()) {
        throw SMTLIBException("Uninterpreted sort '" + s->to_string() + "' is not allowed in logic " + l.name() +
                              " (" + std::string(context) + ")");
    }
    for (Sort* a : s->args()) {
        validate_sort_impl(l, a, context, allowed_dt_names, allowed_sort_vars, seen);
    }
}

} // namespace

void Theory::validate_sort_for_logic(Sort* s, std::string_view context) const {
    if (!has_logic_ || !s) return;
    std::unordered_set<const Sort*> seen;
    validate_sort_impl(logic_, s, context, nullptr, nullptr, seen);
}

void Theory::validate_fun_decl_for_logic(std::string_view name, std::span<Sort* const> param_sorts,
                                         Sort* return_sort) const {
    if (!has_logic_) return;
    std::string ctx = "declare-fun " + std::string(name);
    for (Sort* ps : param_sorts) {
        validate_sort_for_logic(ps, ctx);
    }
    validate_sort_for_logic(return_sort, ctx);
    if (!param_sorts.empty() && !logic_.is_uf()) {
        throw SMTLIBException("Uninterpreted function '" + std::string(name) +
                              "' of arity " + std::to_string(param_sorts.size()) +
                              " is not allowed in logic " + logic_.name());
    }
}

void Theory::validate_datatype_for_logic(const std::vector<RawDatatypeDecl>& decls) const {
    if (!has_logic_) return;
    if (!logic_.is_datatype()) {
        throw SMTLIBException("Datatype declarations are not allowed in logic " + logic_.name());
    }
    std::unordered_set<std::string_view> dt_names;
    for (const auto& d : decls) dt_names.insert(d.name);
    for (const auto& d : decls) {
        std::unordered_set<const Sort*> params(d.sort_params.begin(), d.sort_params.end());
        std::unordered_set<const Sort*> seen;
        std::string ctx = "declare-datatypes " + d.name;
        for (const auto& c : d.ctors) {
            for (Sort* ss : c.selector_sorts) {
                validate_sort_impl(logic_, ss, ctx, &dt_names, &params, seen);
            }
        }
    }
}

void Theory::validate_term_for_logic(Term* root) const {
    if (!has_logic_ || !root) return;
    const Logics& l = logic_;
    std::unordered_map<const Term*, uint32_t> visited;
    std::unordered_set<const Sort*> seen_sorts;
    ConstVarEnv let_env;
    uint32_t env_epoch = 1;
    uint32_t next_epoch = 2;
    struct SavedBinding {
        const TermVariable* var;
        bool had_prev;
        Rational prev_val;
    };
    enum class FrameKind : uint8_t { Visit, EnterLet, ExitScope };
    struct Frame {
        FrameKind kind = FrameKind::Visit;
        const Term* term = nullptr;
        size_t saved_mark = 0;
        uint32_t saved_epoch = 0;
    };
    std::vector<SavedBinding> saved_bindings;
    std::vector<Frame> stack;
    stack.push_back({FrameKind::Visit, root, 0, 0});

    bool is_pure_dl = l.is_difference_logic() && !l.is_nonlinear_arithmetic() &&
                      (l.features() & Logics::LA) == 0;

    while (!stack.empty()) {
        Frame fr = stack.back();
        stack.pop_back();
        if (fr.kind == FrameKind::ExitScope) {
            while (saved_bindings.size() > fr.saved_mark) {
                SavedBinding sb = std::move(saved_bindings.back());
                saved_bindings.pop_back();
                if (sb.had_prev) let_env[sb.var] = sb.prev_val;
                else let_env.erase(sb.var);
            }
            env_epoch = fr.saved_epoch;
            continue;
        }
        if (fr.kind == FrameKind::EnterLet) {
            const LetTerm* lt = fr.term->as_let();
            auto lvars = lt->variables();
            auto lvals = lt->values();
            // Simultaneous binding semantics: evaluate all RHS under the outer let_env
            // (values have already been validated under the outer let_env).
            std::vector<std::pair<const TermVariable*, Rational>> new_consts;
            for (size_t i = 0; i < lvars.size() && i < lvals.size(); ++i) {
                Rational cv;
                if (eval_numeric_constant_term(lvals[i], cv, let_env.empty() ? nullptr : &let_env)) {
                    new_consts.emplace_back(lvars[i], std::move(cv));
                }
            }
            size_t mark = saved_bindings.size();
            uint32_t old_epoch = env_epoch;
            bool changed = false;
            for (TermVariable* lv : lvars) {
                if (auto it = let_env.find(lv); it != let_env.end()) {
                    saved_bindings.push_back({lv, true, it->second});
                    let_env.erase(it);
                    changed = true;
                }
            }
            for (const auto& [lv, cv] : new_consts) {
                bool already_saved = false;
                for (size_t k = mark; k < saved_bindings.size(); ++k) {
                    if (saved_bindings[k].var == lv) { already_saved = true; break; }
                }
                if (!already_saved) saved_bindings.push_back({lv, false, Rational::zero()});
                let_env[lv] = cv;
                changed = true;
            }
            if (changed) {
                env_epoch = next_epoch++;
                stack.push_back({FrameKind::ExitScope, nullptr, mark, old_epoch});
            }
            stack.push_back({FrameKind::Visit, lt->subterm(), 0, 0});
            continue;
        }
        const Term* t = fr.term;
        if (!t) continue;
        auto [vit, inserted] = visited.emplace(t, env_epoch);
        if (!inserted && vit->second == env_epoch) continue;
        vit->second = env_epoch;

        validate_sort_impl(l, t->sort(), "term", nullptr, nullptr, seen_sorts);

        if (t->is_annotated()) {
            stack.push_back({FrameKind::Visit, t->as_annot()->subterm(), 0, 0});
            continue;
        }
        if (t->is_quantified()) {
            if (!l.is_quantified()) {
                throw SMTLIBException("Quantifiers are not allowed in quantifier-free logic " + l.name());
            }
            const QuantifiedFormula* q = t->as_quant();
            for (TermVariable* v : q->variables()) {
                validate_sort_impl(l, v->sort(), "quantifier binder", nullptr, nullptr, seen_sorts);
            }
            size_t mark = saved_bindings.size();
            uint32_t old_epoch = env_epoch;
            bool changed = false;
            for (TermVariable* v : q->variables()) {
                if (auto it = let_env.find(v); it != let_env.end()) {
                    saved_bindings.push_back({v, true, it->second});
                    let_env.erase(it);
                    changed = true;
                }
            }
            if (changed) {
                env_epoch = next_epoch++;
                stack.push_back({FrameKind::ExitScope, nullptr, mark, old_epoch});
            }
            stack.push_back({FrameKind::Visit, q->subformula(), 0, 0});
            continue;
        }
        if (t->is_let()) {
            const LetTerm* lt = t->as_let();
            for (TermVariable* v : lt->variables()) {
                validate_sort_impl(l, v->sort(), "let binder", nullptr, nullptr, seen_sorts);
            }
            // LIFO order: validate values under outer let_env, then EnterLet to bind & visit body.
            stack.push_back({FrameKind::EnterLet, lt, 0, 0});
            for (Term* val : lt->values()) stack.push_back({FrameKind::Visit, val, 0, 0});
            continue;
        }
        if (t->is_lambda()) {
            const LambdaTerm* lm = t->as_lambda();
            for (TermVariable* v : lm->variables()) {
                validate_sort_impl(l, v->sort(), "lambda binder", nullptr, nullptr, seen_sorts);
            }
            stack.push_back({FrameKind::Visit, lm->subterm(), 0, 0});
            continue;
        }
        if (t->is_match()) {
            if (!l.is_datatype()) {
                throw SMTLIBException("match expression is not allowed in logic " + l.name());
            }
            const MatchTerm* mt = t->as_match();
            stack.push_back({FrameKind::Visit, mt->data_term(), 0, 0});
            for (const auto& c : mt->cases()) {
                for (TermVariable* v : c.vars) {
                    validate_sort_impl(l, v->sort(), "match pattern", nullptr, nullptr, seen_sorts);
                }
                stack.push_back({FrameKind::Visit, c.body, 0, 0});
            }
            continue;
        }
        if (!t->is_application()) continue;

        const ApplicationTerm* app = t->as_app();
        FunctionSymbol* fs = app->function();
        std::string_view fname = fs->name();
        auto params = app->parameters();

        if (fs->is_constructor() || fs->is_selector() || fs->is_tester()) {
            if (!l.is_datatype()) {
                throw SMTLIBException("Datatype symbol '" + std::string(fname) +
                                      "' is not allowed in logic " + l.name());
            }
        } else if (fs->is_uninterpreted() && !fs->is_defined() && !fs->is_model_value() &&
                   fs->num_params() > 0 && !l.is_uf()) {
            throw SMTLIBException("Uninterpreted function '" + std::string(fname) +
                                  "' is not allowed in logic " + l.name());
        } else if (fs->is_intern()) {
            if (fname == smtlib::SELECT || fname == smtlib::STORE ||
                fname == smtlib::CONST_SYM || fname == smtlib::DIFF) {
                if (!l.is_array()) {
                    throw SMTLIBException("Array operator '" + std::string(fname) +
                                          "' is not allowed in logic " + l.name());
                }
            } else if (fname == smtlib::TO_REAL || fname == smtlib::TO_INT || fname == smtlib::IS_INT) {
                if (!l.is_ira()) {
                    throw SMTLIBException("Mixed Int/Real operator '" + std::string(fname) +
                                          "' is not allowed in logic " + l.name());
                }
            } else if (fname == smtlib::ABS) {
                bool arg_real = !params.empty() && params[0]->sort()->real_sort()->is_real_sort();
                if (arg_real ? !l.is_has_reals() : !l.is_has_integers()) {
                    throw SMTLIBException(std::string(arg_real ? "Real" : "Integer") +
                                          " operator 'abs' is not allowed in logic " + l.name());
                }
                if (is_pure_dl) {
                    throw SMTLIBException("Operator 'abs' is not allowed in difference logic " + l.name());
                }
            } else if (fname == smtlib::DIV || fname == smtlib::MOD ||
                       fname == smtlib::DIVISIBLE) {
                if (!l.is_has_integers()) {
                    throw SMTLIBException("Integer operator '" + std::string(fname) +
                                          "' is not allowed in logic " + l.name());
                }
                if (!l.is_nonlinear_arithmetic() && (fname == smtlib::DIV || fname == smtlib::MOD)) {
                    const ConstVarEnv* env_ptr = let_env.empty() ? nullptr : &let_env;
                    for (uint32_t i = 1; i < params.size(); ++i) {
                        if (!is_numeric_constant_term(params[i], env_ptr)) {
                            throw SMTLIBException("Nonlinear '" + std::string(fname) +
                                                  "' is not allowed in logic " + l.name());
                        }
                    }
                }
                if (is_pure_dl) {
                    throw SMTLIBException("Operator '" + std::string(fname) +
                                          "' is not allowed in difference logic " + l.name());
                }
            } else if (fname == smtlib::DIVIDE) {
                if (!l.is_has_reals()) {
                    throw SMTLIBException("Real division '/' is not allowed in logic " + l.name());
                }
                if (!l.is_nonlinear_arithmetic()) {
                    const ConstVarEnv* env_ptr = let_env.empty() ? nullptr : &let_env;
                    for (uint32_t i = 1; i < params.size(); ++i) {
                        if (!is_numeric_constant_term(params[i], env_ptr)) {
                            throw SMTLIBException("Nonlinear division '/' is not allowed in logic " + l.name());
                        }
                    }
                }
            } else if (fname == smtlib::MUL) {
                if (!l.is_arithmetic()) {
                    throw SMTLIBException("Arithmetic operator '*' is not allowed in logic " + l.name());
                }
                if (!l.is_nonlinear_arithmetic()) {
                    const ConstVarEnv* env_ptr = let_env.empty() ? nullptr : &let_env;
                    int nonconst = 0;
                    for (Term* p : params) {
                        if (!is_numeric_constant_term(p, env_ptr)) {
                            ++nonconst;
                            if (nonconst >= 2) {
                                throw SMTLIBException("Nonlinear multiplication is not allowed in logic " + l.name());
                            }
                        }
                    }
                }
            } else if (is_arith_poly_name(fname)) {
                if (!l.is_arithmetic()) {
                    throw SMTLIBException("Arithmetic operator '" + std::string(fname) +
                                          "' is not allowed in logic " + l.name());
                }
                if (is_pure_dl && (fname == smtlib::LEQ || fname == smtlib::LT ||
                                   fname == smtlib::GEQ || fname == smtlib::GT)) {
                    const ConstVarEnv* env_ptr = let_env.empty() ? nullptr : &let_env;
                    for (uint32_t i = 0; i + 1 < params.size(); ++i) {
                        check_dl_atom(params[i], params[i + 1], l.name(), fname, env_ptr);
                    }
                }
            } else if (is_pure_dl && (fname == smtlib::EQUALS || fname == smtlib::DISTINCT) &&
                       params.size() >= 2 && params[0]->sort()->is_numeric_sort()) {
                const ConstVarEnv* env_ptr = let_env.empty() ? nullptr : &let_env;
                for (uint32_t i = 0; i + 1 < params.size(); ++i) {
                    check_dl_atom(params[i], params[i + 1], l.name(), fname, env_ptr);
                }
            } else if (is_bv_cmp_name(fname) || is_bv_bin_name(fname) ||
                       is_bv_unary_name(fname) || is_bv_overflow_bin(fname) ||
                       fname == smtlib::CONCAT || fname == smtlib::EXTRACT ||
                       fname == smtlib::REPEAT || fname == smtlib::ZERO_EXTEND ||
                       fname == smtlib::SIGN_EXTEND || fname == smtlib::ROTATE_LEFT ||
                       fname == smtlib::ROTATE_RIGHT || fname == smtlib::BVCOMP ||
                       fname == smtlib::BVNEGO || fname == smtlib::UBV_TO_INT ||
                       fname == smtlib::SBV_TO_INT || fname == smtlib::INT_TO_BV ||
                       fname == smtlib::NAT2BV || fname == smtlib::BV2NAT ||
                       fname == "int2bv" || fname == "bv2int") {
                if (!l.is_bit_vector() && !l.is_floating_point()) {
                    throw SMTLIBException("BitVec operator '" + std::string(fname) +
                                          "' is not allowed in logic " + l.name());
                }
            } else if (fname == smtlib::FP || is_fp_unary_name(fname) || is_fp_pred_unary_name(fname) ||
                       is_fp_cmp_name(fname) || is_fp_bin_no_rm_name(fname) || is_fp_bin_rm_name(fname) ||
                       is_fp_unary_rm_name(fname) || fname == smtlib::FP_FMA ||
                       fname == smtlib::TO_FP || fname == smtlib::TO_FP_UNSIGNED ||
                       fname == smtlib::FP_TO_UBV || fname == smtlib::FP_TO_SBV ||
                       fname == smtlib::FP_TO_REAL || is_fp_special_const_name(fname)) {
                if (!l.is_floating_point()) {
                    throw SMTLIBException("FloatingPoint operator '" + std::string(fname) +
                                          "' is not allowed in logic " + l.name());
                }
                if (fname == smtlib::TO_FP && params.size() == 2 &&
                    params[1]->sort()->real_sort()->is_numeric_sort() &&
                    !l.is_has_reals() && is_numeric_constant_term(params[1])) {
                    // Constant real/rational literal inside ((_ to_fp eb sb) rm <real_const>) is valid in QF_FP!
                    stack.push_back({FrameKind::Visit, params[0], 0, 0});
                    continue;
                }
            } else if (is_string_or_regex_op_name(fname)) {
                if (!l.is_string()) {
                    throw SMTLIBException("String/RegLan operator '" + std::string(fname) +
                                          "' is not allowed in logic " + l.name());
                }
            }
        }

        for (Term* p : params) stack.push_back({FrameKind::Visit, p, 0, 0});
    }
}

} // namespace helix
