"""Generate or check the article-to-Lean index and the two print audits.

The default is read-only. Regeneration after edits needs --write.
"""
import argparse
from pathlib import Path
import re

from build import HERE, ROOT, project, read, require

AUDIT = HERE / "Audit"
PREFIX = "Collatz.Histories."
DECL = re.compile(r"^(?:@\[[^\]]+\]\s+)?(def|lemma|theorem|abbrev|inductive|structure|instance) ([^ :\n]+)", re.M)
TEX = re.compile(r"\\section\{([^}]+)\}|\\begin\{(theorem|lemma|proposition|example|corollary)\}"
                 r"\[([^]]+)\]\\label\{([^}]+)\}")

# One key per result. The order and numbers are read from the actual TeX.
INDEX = {
    "thm:recovery": (
        "component_recovery summable_variation mass_l1 atom_summable stable_mass atom_positive "
        "component_pos cycle_recovery series_lub name_eq array_at array_other array_sum "
        "recovery_l1 misplaced_finite misplaced_zero matched_lower array_error array_recovery_bound scalar_identity scalar_recovery executable_recovery two_columns finite_column_recovery support_stable",
        "A name is the least permanent winner in a component. A nonzero second coordinate gives the least period under $U$. "
        "The least upper bound for escape is over **one sum per actual start**. "
        "The executable limit uses the logarithm of the ratio of two integer products. The two input vectors each span just one period. "
        "The array error is at most the label error plus twice the misassigned limiting mass."),
    "thm:phase": (
        "phase_minima minima omega_derivatives read_phase phase_mass cycle_series escape_series",
        "The phase is the base time minus the competing length. Shares are differences of "
        "logarithmic minima. The sum over integer phases uses `HasSum`, with no prescription for "
        "ordering positive and negative phases."),
    "thm:extrema": (
        "least_mono largest_anti largest_bounds excess_iff rises_iff drops_iff freeze "
        "least_iff_escape maximum_iff integer_rises rational_drops",
        "Each Boolean test compares layers $k+1$ and $k+2$. The two equivalences are separate. "
        "Failure implies eventual constancy of both extrema. The paper does not prove that "
        "either Boolean sequence has arbitrarily late true values."),
    "lem:code": (
        "rows_card offset_odd offset_sum bias_word word_record coded read_code code_iff least_start word_mod translate_word periods "
        "least_iff energy_clock energy_gain",
        "`offset` has both the deletion recursion and the explicit prefix sum. The congruence, realization "
        "and simultaneous translations include the empty word. The two representatives have "
        "the same nonnegative lift index."),
    "lem:table": (
        "B2.table B2.legal_step B2.table_nn B2.table_floor B2.big_gap B2.Path.le_table "
        "B2.table_attains B2.table_period actual identify maxima table_lt row_exists row_unique",
        "The imported table at depth $k+1$ tests exponents 0 through $k+3$. "
        "The zero exponent and illegal entries give zero. The bound on arbitrary histories "
        "is independent of the truncation. `maxima` checks both optimizations on actual starts."),
    "prop:prefix": (
        "win_prefix_le margin_bounds margin_anti record_score score_le displayed_iff label_interval "
        "eventually_mass reindex board_tsum mass_one only_one dyadic_mean",
        "The unrestricted score is set to zero on a loss. Membership also tests the "
        "representative cutoff. A fixed start need not be displayed at its first win."),
    "lem:clocks": (
        "numerator_step numerator_bound duration_bound record_strip guess_winner",
        "The bounds concern a path with a strict improvement. They impose no artificial "
        "cutoff on the set of histories used to define the optimum."),
    "lem:pairs": (
        "parent_eq child_unique lift_unique jump_child scaled_compare earlier_child paired_child "
        "weightAt_child weightAt_nn weightAt_compare weightAt_pairs weightAt_bound",
        "Children are indexed by starting labels. The empty sum at a missing exponent is "
        "zero. The extra comparison at an even exponent gives equality in each odd-even pair."),
    "lem:sparse": (
        "lift_pos lift_mod sparse_card sparse_harmonic harmonic_sharp sparse_sharp",
        "At most $k+1$ distinct positive lift indices lie below or at $2^k$ for one parent. "
        "This is the order-statistic inequality with the index shifted by two. "
        "The reciprocal bound holds for every subset, including the empty set."),
    "prop:births": (
        "fresh_iff sum_layers weighted_bound fresh_third arrival_lower arrival_upper "
        "births_lower births_upper",
        "Both comparisons use the moment at the **new** level. In Lean `births n` is "
        "$B_{n+1}$. The separate estimate `births_bound` uses the old level and is "
        "not needed for the coefficient 27."),
    "lem:moment": (
        "jump_inactive mean_full moment_full size_full size_pos card_active mean_ineq mean_bound "
        "scale_sum moment_step size_step sharp_budget",
        "The active-row expressions equal the full-period moments. Lean uses $b\\sqrt b$ "
        "and the cubic inequality in `young`. The rational majorants are $874/1000$ "
        "and $96455/100000$. The strict budget uses the same-depth birth bound."),
    "thm:variation": (
        "balance variation_split variation_total summable_births summable_loss summable_variation "
        "mass_l1 board_limit error_identity missing_le tail_bound decrease_gap "
        "corrected_decreases corrected_limit excess_lt_corrected corrected_inf",
        "The sum of variations starts at zero. `total` includes the fixed row. The strict "
        "bound on missing mass controls eventual atoms currently absent, with no bound "
        "on the time of the last loss. The infimum is over positive depths only."),
    "lem:tail": (
        "parity_sum high_card low_image count_raw count_step visit_bound uniform_tail "
        "high_bound high_sum infinite_bound",
        "`Simple n x` concerns the first $n$ inputs and excludes the terminal vertex. "
        "An infinite such sequence is an injective forward orbit. The power estimate "
        "uses the integer exponent 25 and entails the stated decay."),
    "lem:common": (
        "first_reduce First.simple Escapes.avoid late_first common_time above_phase "
        "phase_limit_finite phase_limit_infinite",
        "`Below x c` means $c<E_n(x)$ at some finite $n$. The uniform meeting time is "
        "chosen before the phase, source and coordinate. The infinite case is expressed "
        "by convergence to the order filter `atTop`."),
    "lem:local": (
        "significant_last cost_local future_local",
        "Local statements use neighborhoods of the proposed real limit. A shorter path "
        "has a source prime to three. The sign reverses on passing to the energy difference."),
    "prop:derived": (
        "unit_points future_wf well_order exact_least floor_least minima derived_sandwich "
        "closure_units derivatives omega_derivatives finite_initial",
        "The derivative is the topological derived set, with the point itself deleted "
        "in the accumulation condition. Order zero is included in the intersection at omega. "
        "`finite_initial` includes the boundary of the interval."),
    "prop:stable": (
        "floor_eventual inc_eventual floor_rec share_pos from_minimum permanent_point "
        "winner_unique phase_rule normalized_source read_phase stable_score stable_mass atom_positive",
        "The integer equation $n-k=i$ keeps negative phases in scope. Equality holds "
        "at every sufficiently late aligned endpoint. `HasOddPart` allows negative as well "
        "as positive powers of two by clearing denominators."),
    "prop:sum": (
        "finite_coverage interval_lower Returns.floor_shift cycle_shares cycle_recovery "
        "cycle_series fixed_share small_share phase_threshold all_phases_iff forward_sum series_lub escape_series component_pos has_permanent",
        "Lean compares sums on finite phase intervals with finite sums of atoms first. "
        "In the escaping case a forward series is identified by its partial sums. "
        "The proof does not require a maximizing source. At any fixed phase a share greater than $\\log(10/9)$ characterizes the component of one."),
    "prop:tails": (
        "tail_shares next_share energy_floor tail_max winner_dominates winner_lub "
        "strict_energy attained_iff_first escape_infinite",
        "The bound on the phase is inclusive. The first positive share in this tail identifies a "
        "maximizer of forward energy. The supremum over the whole component is attained exactly "
        "when the phases of positive share have a least element. A winner's orbit sum need not be its share."),
    "prop:groups": (
        "group_safe observed_length seen_eventual singleton_one seen_one unresolved "
        "observed_one explore_eq wave_eq reachable_eq assign_eq readBlock_pos readBlock_exact readBlock_log grouped_l1 "
        "seen_leader observed_pos_iff array_pos_iff support_stable absent_stable",
        "Meetings can use unequal times. Return lengths are differences of times on a "
        "single path. Finite reachability uses at most one round per visible label. "
        "The name and period stabilize separately for each permanent winner. At each fixed pair the presence of mass eventually agrees with the limit."),
    "thm:separate": (
        "simple_cutoff detected_iff detected_sound test_correct certificate_iff certificate_complete fixed_detection "
        "periodic_separation escape_separation finite_cycle_detection fires_eventually",
        "Soundness holds on any odd row. The existence test also requires an active row "
        "different from one. Success is a finite cycle certificate. A failed test gives "
        "no escape certificate."),
    "thm:rotation": (
        "turn_total turn_excess turn_lower turn_factor_lower eventually_ready Ready.next Ready.later "
        "last_on_turn value_rotation inc_rotation factor_rotation turn_equal turn_product turn_continue "
        "turn_permanent turn_entered turn_labels turn_card turn_bound checkTurn_iff checkTurn_stops "
        "turnStarts_exact fixed_turn_example finite_iff_cyclic",
        "The product is bounded below at every positive depth. The stopping test on a supplied cycle "
        "checks **all** its rows. Once it succeeds, its active rows give the permanent winners and "
        "their exact masses. It is sufficient for equality, not necessary. The comparison in 6.1 "
        "for the existence of an extra cycle is a different test."),
    "cor:sums": (
        "conventional_iff shortcut_iff conjecture_iff_permanent excess_iff board_iff product_iff "
        "infimum_iff arbitrarily_small cycleTotal_pos escapeTotal_pos two_obstructions split_criterion",
        "The ordinary map is unaccelerated at an odd input. Only positive integers occur in "
        "the conjecture. A cycle outside the fixed component and the existence of an escaping "
        "orbit are tested separately."),
    "lem:all": (
        "ones_data ones_label ones_score outside_large least_isLeast peak_isGreatest "
        "largest_isGreatest largest_bounds",
        "The all-one word is displayed. Its score dominates the scores of omitted winners. "
        "`peak` is the logarithm of `largest`."),
    "ex:four": (
        "fixed_price fixed_factor example_prices example_values win_seven win_nine opening_paths "
        "opening_blocks fourth_least fourth_largest seven_before fifth_price fifth_least "
        "opening_extra adjacent_peaks changes_apart",
        "Natural-number equalities are checked by kernel reduction. The extremal claims "
        "also use global bounds, so they do not rely on the omission of other rows. "
        "The table in the introduction shows a selection of rows only."),
    "prop:short": (
        "direct_exclusion proper_prefix loses_at_equal_length shorter_tie signed_endpoint signed_dominance signed_least "
        "signed_peak veto_iff single_endpoint infinitely_many_vetoes every_admissible",
        "A tie with a shorter history rules out a record. At an individual start, a "
        "positive signed difference need not imply a record. The depth-twelve example "
        "from the earlier paper includes records at every nonempty proper prefix. The example at 23 is a tie."),
    "lem:shortest": (
        "shortest_exists shortest_positive witness_price shortest_strip relative_price shortest_clocks strip_alone",
        "Only the length is minimized. Lean first compares the clocks as natural numbers, "
        "so truncating subtraction cannot introduce negative exponents. The endpoint "
        "condition is part of `Witness` throughout. The starts 31 and 209 satisfy the strip and clock tests with distinct endpoints."),
    "thm:row": (
        "trace_spec clock_exact trial_safe winning_bid next_exact row_exact row_increase decode "
        "decoded_iff row_translate readColumn_eq support_eq readLeast_eq readMaximum_eq read_factor count_trials "
        "trace_length_bound integer_sizes counted_three counted_clock counted_bid sweep_out sweep_ops "
        "counted_next_out counted_next_ops counted_correct counted_exact counted_cubic high_bid high_row counted_bits counted_solver",
        "Lean checks the recurrence, integrality, both decoding directions, trial counts, "
        "replay length sum and explicit integer bounds. The implementation `countedRow` "
        "charges one per primitive and tracks the maximum of all primitive results. "
        "Its output, exact count and bit bound are proved together in `counted_solver`. "
        "Loop control and bookkeeping are free in this model."),
    "cor:integer": (
        "veto_exact rise_test riseAt_iff dropAt_iff integer_rises rational_drops",
        "This comparison takes the current minimum as input and computes one row at its "
        "next endpoint. Finding the current minimum is a separate task. The full "
        "Boolean sequences include the finite search over the indicated period."),
}

DEFINITIONS = """
B2.prev B2.legal B2.entry B2.table offset Positive Realizes CodeAt dur gain bias toll cost value inc jump Win signed score
rows active labels mass board fresh parent liftNo lastGap children delta weight weightAt births Permanent margin meanJump power moment size loss
variation atom total excess Simple highTerm unseen missing corrected Point points units future futureUnits
infinityCost Below roof exactMin floorAt share Source Meets Escapes Cyclic period component
orbitEnergies tailEnergies name tag seen group edge lengths observed limitArray misplacedAt misplaced matchedAt named cycleTerm escapeTerm
cycleTotal escapeTotal turn Ready checkTurn turnStarts cutoffProduct Detected ExtraCycle AnyEscape Fires ordinary ReachesOne CollatzConjecture
OddConjecture other least largest factor Rises Drops Admissible Witness Vetoed Shortest traceClock
guess price bid trials nextRow row vetoTest visibleRows readStart supportOf readLeast readMaximum
plusOp minusOp timesOp divOp parityOp shiftOp selectOp minOp countedThree countedClock
countedBid countedSweep countedNext countedRow
explore reachable assign readBlock column slot readColumn fromColumns certificate cycleFlag riseAt dropAt InfinitelyOften
""".split()

INTRO = r"""# Verification index

[Article](paper/main.pdf) · [TeX](paper/main.tex) · [Build and checks](README.md#building-and-checking) · [Result audit](lean/Audit/Main.lean) · [Definitions](lean/Audit/Definitions.lean) · [Premises](lean/Audit/Contracts.lean) · [Axiom closure](lean/Audit/Closure.lean)

## Scope

All **29 numbered mathematical results** have proofs in Lean, sometimes assembled from several declarations or specialized from a more general theorem. The costed implementation in [8.1](#r8-1) computes the same prices and tracks the operation count and largest primitive result. Neither compiler performance nor the accompanying Python checks are formalized. No external number-theoretic hypothesis is used. This article proves equivalences with the Collatz conjecture and leaves the conjecture open.

| Question | Starting points |
| --- | --- |
| How do two tables determine a finite array? | [Grouping and products](#r5-4), [individual rows](#r8-1) |
| What is recovered in the limit? | [Component recovery](#r1-1), [summing the phases](#r5-2), [separation](#r6-1) |
| How many winners persist? | [Escaping components](#r5-3), [rotation on a given cycle](#r6-2) |
| Can an atom win forever and have zero mass? | [Phase minima](#r1-2), [exact stabilization](#r5-1) |
| What does the correction bound? | [Births](#r3-2), [moments](#r3-3), [variation and error](#r3-4) |
| How do the equivalents differ? | [Two extrema](#r1-3), [scalar tests](#r6-3), [one endpoint](#r7-3), [integer test](#r8-2) |

## Reading the statements

Unqualified declarations below are in `Collatz.Histories`. `B2.` denotes `Collatz.B2.` in the earlier project. The ordinary and shortcut maps act on natural numbers. The odd map is totalized in Lean, and statements about its positive odd orbits use `x%2=1`. The arrays extend by zero off their support. `∀ᶠ n in atTop` means “for all sufficiently large $n$”. The index of an array is a pair of natural numbers.

| Article | Lean | Convention |
| --- | --- | --- |
| $S_n,G_n,h_n,E_n$ | `dur`, `gain`, `bias`, `cost` | Length first, start second |
| $H_n,V_n,b_n,R_n$ | `B2.table`, `value`, `jump`, `factor` | Length first, endpoint second. `inc` is the log factor |
| $Y_n,\mathcal X_n,\mu_n$ | `rows`, `labels`, `mass` | `score` is the unrestricted $f_n$, `atom` its limit |
| $A_n,B_{n+1},\mathcal L_n$ | `board n`, `births n`, `loss n` | `mass 0` is zero. Births enter at the next layer |
| $J_n,D_n,\mathcal U_n(K)$ | `meanJump n`, `size n`, `corrected K n` | `upper` is the auxiliary specialization $K=28$ |
| $c_i,q_i,w_i$ | `exactMin x i`, `floorAt x i`, `share x i` | Logarithmic coordinates. `points` and `future` precede closure |
| $\nu_n,\nu$ | `observed`, `limitArray` | `seen` and `tag` use the observed and true pairs |
| $\varepsilon_n$ | `misplaced n` | The sum of $f$ over visible labels sent to an incorrect pair |
| $C$, cycle test | `turn`, `Ready`, `checkTurn`, `turnStarts` | Fixed cycle supplied, including inactive rows. For depth $n=k+1$, use `turnStarts C k` |
| $m_n,\log M_n,M_n$ | `least`, `peak`, `largest` | Positive levels. The fixed label or row is removed |
| $p_n(y)$ | `row n y` | At layer $n=k+1$ the two columns are `row k` and `row (k+1)` |

The [premise checks](lean/Audit/Contracts.lean) restate the principal targets independently, including the ordinary positive-integer conjecture, both optimizations, the supremum over orbit sums, the finite and omega derivatives, thresholds and executable comparisons. These checks guard against extra arguments. The [closure scan](lean/Audit/Closure.lean) checks all visible project declarations, including generated ones, against the three permitted Lean axioms. Neither a successful build nor the links themselves establish that an informal statement has been interpreted correctly.

## Numbered results
"""


def qualify(key):
    return "Collatz." + key if key.startswith("B2.") else PREFIX + key


def declarations():
    """Short name -> source path, line and kind."""
    out = {}
    for module, path in project(False).items():
        if module.startswith("Collatz."):
            continue
        source = read(path)
        prefix = "B2." if module.startswith("Records.") else ""
        for m in DECL.finditer(source):
            key = prefix + m[2]
            require(key not in out, f"Duplicate name {key}")
            link = path.relative_to(ROOT.parent).as_posix()
            link = "../" + link if prefix else str(path.relative_to(ROOT).as_posix())
            out[key] = (link, 1 + source.count("\n", 0, m.start()), m[1])
    return out


def paper():
    source = read(ROOT / "paper" / "main.tex")
    section = pos = 0
    items = []
    for m in TEX.finditer(source):
        if m[1]:
            section += 1
            pos = 0
            continue
        pos += 1
        items.append((f"{section}.{pos}", m[2].title(), m[3], m[4],
                      1 + source.count("\n", 0, m.start())))
    count = len(re.findall(r"\\begin\{(?:theorem|lemma|proposition|example|corollary)\}", source))
    require(count == len(items) == 29 and [it[3] for it in items] == list(INDEX),
            "Change in TeX theorem order, count, heading or label")
    return items


def audit_header(title):
    return ["module", "", "import Histories", "", f"/-! {title}",
            "Generated by checks/verification_index.py. -/", ""]


def checks(lines, key, definitions=False):
    name = qualify(key)
    lines.extend([f"#check {name}", f"#print axioms {name}"])
    if definitions:
        lines.append(f"#print {name}")


def generate():
    sources = declarations()
    items = paper()
    main = audit_header("Numbered statements, with hypotheses and axiom reports.")
    defs = audit_header("Definitions behind the statements.")
    md = [INTRO.rstrip()]
    for key in DEFINITIONS:
        require(sources[key][2] == "def", f"Definition expected at {key}")
        checks(defs, key, True)
    for num, kind, title, label, line in items:
        keys, note = INDEX[label]
        heading = f"{kind} {num} · {title}"
        md.extend(["", f'<a id="r{num.replace(".", "-")}"></a>', "", f"### {heading}", "",
                   f"[`{label}`](paper/main.tex#L{line}) · [Audit](lean/Audit/Main.lean#L{len(main)+1})",
                   "", note, ""])
        main.append(f"-- {num} {label} | {title}")
        links = []
        for key in keys.split():
            path, lineno, _ = sources[key]
            links.append(f"[`{key}`]({path}#L{lineno})")
            checks(main, key)
        md.append(" · ".join(links))
        main.append("")
    return {ROOT / "verification.md": "\n".join(md) + "\n",
            AUDIT / "Main.lean": "\n".join(main),
            AUDIT / "Definitions.lean": "\n".join(defs) + "\n"}


def check_index(write=False):
    for path, content in generate().items():
        if write:
            path.write_text(content, encoding="utf-8", newline="\n")
        require(path.is_file() and read(path) == content,
                f"Review the mapping, then run verification_index.py --write for {path.name}")
    return len(INDEX)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace generated index and two audits")
    args = parser.parse_args()
    print(f"{check_index(args.write)} numbered statements. Source links and audit commands agree.")
