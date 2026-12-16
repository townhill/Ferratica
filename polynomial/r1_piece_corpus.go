package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/parser"
)

// This file implements the R1.0 piece corpus of
// implementation_plan_research_grade_certificates_knapsack_cyclotomic.md: the reformed
// single-radical pieces y^D = M(x) that the A3 Kummer route conservatively declines, plus
// standalone hyperelliptic representatives, each classified by genus, integral-basis model
// size, and the cheap A3 gate that currently decides it. The report is the decision gate for
// plan R1 (wire the Trager/Schultz divisor-torsion log part): it counts how many declined
// pieces fall inside the existing algebraic model budget, i.e. the surface R1 would decide.

// r1ModelBudget mirrors algebraic.maxIntegralBasisModelSize (= 32): extension degree D times
// deg(M). The polynomial package cannot import algebraic (import cycle), so the constant is
// replicated here for corpus accounting only; degree-2 extensions are exempt from the budget
// (they use the fast quadratic integral-basis path regardless of radicand degree).
const r1ModelBudget = 32

const (
	r1GateRational        = "rational"                         // no radical: handled by the rational core
	r1GatePurePowerExempt = "pure_power_certificate"           // monomial radicand: complete lcm certificate
	r1GateShiftedExempt   = "shifted_linear_power_certificate" // (x-a)^k radicand: genus-0 substitution certificate
	r1GateCrossDegree     = "cross_radical_degree_gate"        // active >= 2, deg M > 4: A3 declines
	r1GateCertBudget      = "single_radical_cert_budget"       // D >= 3, nontrivial denominator: A3 declines
	r1GateRecurses        = "recurses_into_integrator"         // A3 lets the piece into the full pipeline
)

type r1PieceEntry struct {
	Case        string
	Powers      []int
	D           int
	M           string
	MPoly       *PolyOverField // the radicand as a polynomial in the base variable
	Coeff       *RationalFunc  // the piece coefficient c(x) (nil for standalone entries)
	DegM        int
	Genus       int
	Irreducible bool
	ModelSize   int // D * deg(M); budget applies only for D >= 3
	FitsBudget  bool
	Gate        string
}

// R1CorpusPiece is the exported view of an R1.0 corpus entry, consumed by the algebraic
// package's R1.1 Hermite/integral-basis harness (the polynomial package cannot be imported
// from there in reverse, so the corpus is exported here).
type R1CorpusPiece struct {
	Case        string
	D           int
	MPoly       *PolyOverField
	Coeff       *RationalFunc
	Genus       int
	Irreducible bool
	ModelSize   int
	FitsBudget  bool
	Gate        string
}

// R1PieceCorpusEntries exports the R1.0 corpus for cross-package harnesses.
func R1PieceCorpusEntries() []R1CorpusPiece {
	summary := r1PieceCorpus()
	out := make([]R1CorpusPiece, 0, len(summary.Entries))
	for _, e := range summary.Entries {
		out = append(out, R1CorpusPiece{
			Case:        fmt.Sprintf("%s %v", e.Case, e.Powers),
			D:           e.D,
			MPoly:       e.MPoly,
			Coeff:       e.Coeff,
			Genus:       e.Genus,
			Irreducible: e.Irreducible,
			ModelSize:   e.ModelSize,
			FitsBudget:  e.FitsBudget,
			Gate:        e.Gate,
		})
	}
	return out
}

type r1PieceCorpusSummary struct {
	Entries []r1PieceEntry
	// DeclinedInBudget counts entries the A3 gates decline (cross-degree or cert-budget)
	// whose curve fits the algebraic model budget — the R1-decidable surface.
	DeclinedInBudget    int
	DeclinedOutOfBudget int
	GenusZeroDeclined   int
}

// SuperellipticGenus computes the genus of the projective normalization of y^D = M(x) by
// Riemann-Hurwitz over the x-line, using the squarefree decomposition of M:
//
//	2g - 2 = -2D + Σ_i deg(A_i) · (D - gcd(D, i)) + (D - gcd(D, deg M)),
//
// where M = content · Π A_i^i is the squarefree decomposition (each root of A_i is a finite
// branch point with local exponent i) and the last term accounts for the places over
// x = ∞. The formula assumes y^D - M is IRREDUCIBLE, which holds iff M is not a perfect p-th
// power for any prime p | D (Capelli for binomials with the -4 caveat not arising here since
// M is non-constant and 4 ∤ D cases below are flagged separately); reducible models are
// reported with ok=false and must be split before genus makes sense.
func SuperellipticGenus(D int, M *PolyOverField) (genus int, irreducible bool, err error) {
	if D < 2 || M == nil || M.IsZero() || M.Degree() < 1 {
		return 0, false, fmt.Errorf("SuperellipticGenus: need D >= 2 and nonconstant M")
	}
	for _, p := range distinctPrimeDivisors(D) {
		if _, isPow, perr := nthRootPolyOverFieldIfPerfectPower(M, p); perr == nil && isPow {
			return 0, false, nil
		}
	}
	sq, err := Squarefree(M)
	if err != nil {
		return 0, false, fmt.Errorf("SuperellipticGenus: squarefree failed: %w", err)
	}
	sum := 0
	for mult := 1; mult < len(sq); mult++ {
		f := sq[mult]
		if f == nil || f.Degree() < 1 {
			continue
		}
		sum += f.Degree() * (D - gcdInt(D, mult))
	}
	sum += D - gcdInt(D, M.Degree())
	twoGMinus2 := -2*D + sum
	if (twoGMinus2+2)%2 != 0 {
		return 0, true, fmt.Errorf("SuperellipticGenus: odd Euler characteristic for D=%d deg=%d", D, M.Degree())
	}
	g := (twoGMinus2 + 2) / 2
	if g < 0 {
		return 0, true, fmt.Errorf("SuperellipticGenus: negative genus for D=%d M=%s", D, M.String())
	}
	return g, true, nil
}

// r1ClassifyPieceGate replicates the cheap A3 piece gates of
// integrateKummerElementPiecesCore (which must stay the source of truth for behavior; this is
// accounting only).
func r1ClassifyPieceGate(active, D int, mk *PolyMV, coeff *RationalFunc, variable string) string {
	if active == 0 {
		return r1GateRational
	}
	if polyMVIsPureVarPower(mk, variable) {
		return r1GatePurePowerExempt
	}
	if _, _, okShift := polyMVIsShiftedLinearPower(mk, variable); okShift {
		return r1GateShiftedExempt
	}
	if active >= 2 && polyMVDegreeInVar(mk, variable) > maxReformedCrossRadicalDegree {
		return r1GateCrossDegree
	}
	if D >= 3 && coeff != nil && coeff.Den != nil && !coeff.Den.IsOne() {
		return r1GateCertBudget
	}
	return r1GateRecurses
}

// r1PieceCorpusCases returns the compositum inputs whose A3-decomposed pieces form the
// corpus, plus standalone single-radical representatives entered directly.
func r1PieceCorpusCases() []kummerRouteCorpusCase {
	return []kummerRouteCorpusCase{
		{Name: "independent 3x3 cube-root sum", Expr: "1/((1+x)^(1/3)+(1+x^2)^(1/3))", Variable: "x"},
		{Name: "independent mixed 2x3 sum", Expr: "1/(sqrt(1+x)+(1+x^2)^(1/3))", Variable: "x"},
	}
}

// r1StandalonePieces are single-radical families recorded directly: the cross-reform
// boundary, the high-genus hyperelliptic family (the jrwc/B5 no-hang corpus), and a genus-1
// cubic-radical representative of the declined Kummer pieces.
func r1StandalonePieces(x *PolyMV) []struct {
	name string
	D    int
	M    *PolyMV
} {
	one := polyOne
	onePlusX := x.Add(one)
	onePlusX2 := x.Mul(x).Add(one)
	twoPlusX2 := x.Mul(x).Add(NewPolyConst(big.NewRat(2, 1)))
	deg6 := polyMVPow(x, 6).Add(polyMVPow(x, 4)).Add(x.Mul(x)).Add(one) // 1+x^2+x^4+x^6
	return []struct {
		name string
		D    int
		M    *PolyMV
	}{
		{"standalone sqrt cross-reform boundary", 2, onePlusX2.Mul(twoPlusX2)},
		{"standalone hyperelliptic g=2 (jrwc family)", 2, deg6},
		{"standalone cubic radical of (1+x)(1+x^2)", 3, onePlusX.Mul(onePlusX2)},
	}
}

// R1PieceCorpusString builds and formats the R1.0 piece corpus report.
func R1PieceCorpusString() string {
	summary := r1PieceCorpus()
	var b strings.Builder
	fmt.Fprintf(&b, "r1_piece_corpus: entries=%d; declined_in_budget=%d; declined_out_of_budget=%d; genus0_declined=%d",
		len(summary.Entries), summary.DeclinedInBudget, summary.DeclinedOutOfBudget, summary.GenusZeroDeclined)
	b.WriteString("\npieces:")
	for _, e := range summary.Entries {
		irr := "irreducible"
		if !e.Irreducible {
			irr = "REDUCIBLE-MODEL"
		}
		fmt.Fprintf(&b, "\n  %s %v: D=%d degM=%d genus=%d model=%d fits_budget=%t gate=%s (%s) M=%s",
			e.Case, e.Powers, e.D, e.DegM, e.Genus, e.ModelSize, e.FitsBudget, e.Gate, irr, e.M)
	}
	return b.String()
}

func r1PieceCorpus() r1PieceCorpusSummary {
	var summary r1PieceCorpusSummary
	add := func(entry r1PieceEntry) {
		summary.Entries = append(summary.Entries, entry)
		declined := entry.Gate == r1GateCrossDegree || entry.Gate == r1GateCertBudget
		if !declined {
			return
		}
		if entry.Genus == 0 && entry.Irreducible {
			summary.GenusZeroDeclined++
		}
		if entry.FitsBudget {
			summary.DeclinedInBudget++
		} else {
			summary.DeclinedOutOfBudget++
		}
	}

	for _, tc := range r1PieceCorpusCases() {
		for _, e := range r1ExtractPieces(tc) {
			add(e)
		}
	}

	x := NewPolyVar("x")
	for _, sp := range r1StandalonePieces(x) {
		entry := r1EntryForCurve(sp.name, nil, sp.D, sp.M, nil, 1, "x")
		add(entry)
	}
	return summary
}

// r1ExtractPieces runs the same rationalization + reform walk as the A3 route (via the
// existing Kummer internals) and classifies every nonzero piece.
func r1ExtractPieces(tc kummerRouteCorpusCase) []r1PieceEntry {
	parsed, errs := parser.Parse(tc.Expr)
	if len(errs) > 0 || parsed == nil {
		return nil
	}
	variable := tc.Variable
	norm := normalizeIntegrationServiceAST(parsed, variable)
	builder := NewFieldBuilder(variable)
	rf, err := builder.BuildNormalized(norm)
	if err != nil || rf == nil || builder.Field == nil {
		return nil
	}
	rads, _, _, ok := monomialRadicalsFromField(builder.Field)
	if !ok || len(rads) < 2 {
		return nil
	}
	num := reduceRadicalsModTower(rf.Num, rads)
	den := reduceRadicalsModTower(rf.Den, rads)
	ratElem, _, _, ok := kummerRationalizeByInverseWithNorm(num, den, rads, variable)
	if !ok {
		return nil
	}

	var out []r1PieceEntry
	for _, powers := range kummerBasisPowers(rads) {
		coeff := ratElem.coeff(powers).Simplify()
		if coeff == nil || coeff.IsZero() {
			continue
		}
		active := 0
		D := 1
		mk := polyOne
		for i, k := range powers {
			if k > 0 {
				active++
				D = lcmInt(D, rads[i].d)
			}
		}
		for i, k := range powers {
			if k > 0 {
				mk = mk.Mul(polyMVPow(rads[i].g, k*D/rads[i].d))
			}
		}
		entry := r1EntryForCurve(tc.Name, powers, D, mk, coeff, active, variable)
		out = append(out, entry)
	}
	return out
}

func r1EntryForCurve(caseName string, powers []int, D int, mk *PolyMV, coeff *RationalFunc, active int, variable string) r1PieceEntry {
	entry := r1PieceEntry{
		Case:   caseName,
		Powers: append([]int{}, powers...),
		D:      D,
		M:      mk.String(),
	}
	pof := convertPolyMVToPolyOverField(mk, variable)
	if pof != nil {
		entry.DegM = pof.Degree()
	}
	entry.MPoly = pof
	entry.Coeff = coeff
	entry.Gate = r1ClassifyPieceGate(active, D, mk, coeff, variable)
	entry.ModelSize = D * entry.DegM
	// Degree-2 extensions are exempt from the algebraic model budget (fast quadratic path).
	entry.FitsBudget = D == 2 || entry.ModelSize <= r1ModelBudget
	if entry.Gate != r1GateRational && pof != nil && entry.DegM >= 1 && D >= 2 {
		if g, irr, err := SuperellipticGenus(D, pof); err == nil {
			entry.Genus = g
			entry.Irreducible = irr
		}
	} else {
		entry.Irreducible = true
	}
	return entry
}
