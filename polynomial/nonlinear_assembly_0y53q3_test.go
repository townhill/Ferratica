package polynomial

import (
	"errors"
	"strings"
	"testing"

	"ferratica/parser"
)

// Regression tests for Ferratica-0y53q.3 (review finding T7): IntegrateNonlinear, the
// integrator for monomials with deg(Dt) >= 2 (Bronstein, Symbolic Integration I, Sect. 5.11,
// printed pp.172-173, Bronstein/Images/Chapter 5/page_188.png and page_189.png).
//
// Every positive is checked here, independently of the implementation, by exact differentiation:
// f - D(GNum/GDen) - D(Σ LogParts) = Residual with Residual ∈ k. A negative is accepted only from
// ResidueReduce (Thm 5.6.1); every case that would need Corollary 5.11.1 (S^irr = ∅, which the
// code cannot certify) must be a decline wrapping ErrRischDEUndecided.

// nl0y53qRF parses src as a rational function in x and the free symbols t (and L), which the
// builder keeps as plain variables.
func nl0y53qRF(t *testing.T, src string) *RationalFunc {
	t.Helper()
	e, errs := parser.Parse(src)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", src, errs)
	}
	r, err := NewFieldBuilder("x").Build(e)
	if err != nil {
		t.Fatalf("convert %q: %v", src, err)
	}
	return r.Simplify()
}

// nl0y53qD returns D on Q(x)(t) with Dx = 1 and Dt = eta.
func nl0y53qD(t *testing.T, eta string) *DiffOperator {
	t.Helper()
	return &DiffOperator{VarDeriv: map[string]*RationalFunc{"x": rationalOne, "t": nl0y53qRF(t, eta)}}
}

func nl0y53qFrac(t *testing.T, f *RationalFunc) (*PolyOverField, *PolyOverField) {
	t.Helper()
	num := RationalFuncToPolyOverField(NewRationalFunc(f.Num, polyOne), "t")
	den := RationalFuncToPolyOverField(NewRationalFunc(f.Den, polyOne), "t")
	if num == nil || den == nil {
		t.Fatalf("cannot split %v over t", f)
	}
	return num, den
}

// nl0y53qCheck asserts the exact identity f - D(g) = Residual ∈ k for an elementary result.
func nl0y53qCheck(t *testing.T, name string, D *DiffOperator, f *RationalFunc, res *IntegrateNonlinearResult) {
	t.Helper()
	if !res.IsElementary {
		t.Fatalf("%s: expected beta = 1, got IsElementary = false", name)
	}
	g, err := polyOverFieldFracToRationalFuncMultivariate(res.GNum, res.GDen)
	if err != nil {
		t.Fatalf("%s: g: %v", name, err)
	}
	lNum, lDen, err := differentiateLogParts(res.LogParts, D)
	if err != nil {
		t.Fatalf("%s: D(log parts): %v", name, err)
	}
	dl, err := polyOverFieldFracToRationalFuncMultivariate(lNum, lDen)
	if err != nil {
		t.Fatalf("%s: D(log parts): %v", name, err)
	}
	residual := res.Residual
	if residual == nil {
		residual = rationalZero
	}
	if rationalFuncDependsOnVar(residual, "t") {
		t.Fatalf("%s: residual %v is not in k", name, residual)
	}
	if diff := f.Sub(D.DerivRationalFunc(g)).Sub(dl).Sub(residual).Simplify(); !diff.IsZero() {
		t.Fatalf("%s: f - D(g) - residual = %v != 0 (g = %v, logs = %v, residual = %v)", name, diff, g, res.LogParts, residual)
	}
}

type nl0y53qCase struct {
	name, eta, f string
	// wantRational / wantResidual, when set, are the expected rational part and residual.
	wantRational, wantResidual string
	wantLogs                   int
}

func nl0y53qRun(t *testing.T, c nl0y53qCase) {
	t.Helper()
	D := nl0y53qD(t, c.eta)
	f := nl0y53qRF(t, c.f)
	num, den := nl0y53qFrac(t, f)
	res, err := IntegrateNonlinear(num, den, D, "t")
	if err != nil {
		t.Fatalf("%s: Dt = %s, f = %s: %v", c.name, c.eta, c.f, err)
	}
	nl0y53qCheck(t, c.name, D, f, res)
	if c.wantRational != "" {
		g, _ := polyOverFieldFracToRationalFuncMultivariate(res.GNum, res.GDen)
		if diff := g.Sub(nl0y53qRF(t, c.wantRational)).Simplify(); !diff.IsZero() {
			t.Fatalf("%s: rational part %v, want %s", c.name, g, c.wantRational)
		}
	}
	if c.wantResidual != "" {
		if diff := res.Residual.Sub(nl0y53qRF(t, c.wantResidual)).Simplify(); !diff.IsZero() {
			t.Fatalf("%s: residual %v, want %s", c.name, res.Residual, c.wantResidual)
		}
	}
	if c.wantLogs >= 0 && len(res.LogParts) != c.wantLogs {
		t.Fatalf("%s: %d log parts %v, want %d", c.name, len(res.LogParts), res.LogParts, c.wantLogs)
	}
}

// TestNonlinear0y53q3ReviewRows reproduces every T7 row of the reverification report.
func TestNonlinear0y53q3ReviewRows(t *testing.T) {
	for _, c := range []nl0y53qCase{
		// Dt = x - t^2: the polynomial part of f was added twice (G = 2t).
		{name: "f = Dt", eta: "x - t^2", f: "x - t^2", wantRational: "t", wantResidual: "0"},
		{name: "f = 2Dt", eta: "x - t^2", f: "2*x - 2*t^2", wantRational: "2*t", wantResidual: "0"},
		// f = Dt/t = x/t - t: was "not elementary" although ResidueReduce found log t.
		{name: "f = Dt/t", eta: "x - t^2", f: "(x - t^2)/t", wantRational: "0", wantResidual: "0", wantLogs: 1},
		// Dt = t^2 + t: t and t + 1 are special. f = t + 1 = Dt/t was "not elementary".
		{name: "Dt = t^2+t, f = t+1", eta: "t^2 + t", f: "t + 1", wantRational: "0", wantResidual: "0", wantLogs: 1},
		{name: "Dt = t^2+t, f = Dt", eta: "t^2 + t", f: "t^2 + t", wantRational: "t", wantResidual: "0"},
		{name: "Dt = t^2+1, f = Dt", eta: "t^2 + 1", f: "t^2 + 1", wantRational: "t", wantResidual: "0"},
	} {
		t.Run(c.name, func(t *testing.T) { nl0y53qRun(t, c) })
	}
}

// TestNonlinear0y53q3SpecialDenominatorDeclines: Dt = t^2 + t, f = 1/t. t is special (t | Dt);
// Sect. 5.11 excludes special denominators and the code used to return G = x (the correct
// antiderivative is -1/t - x: with theta = 1 + 1/t, D(theta) = -theta). Now a typed decline.
func TestNonlinear0y53q3SpecialDenominatorDeclines(t *testing.T) {
	for _, c := range []struct{ eta, f string }{
		{"t^2 + t", "1/t"},
		{"t^2 + t", "1/(t + 1)"},
		{"t^2 + t", "x/t^2 + t"},
		{"t^2 + 1", "1/(t^2 + 1)"},
	} {
		D := nl0y53qD(t, c.eta)
		num, den := nl0y53qFrac(t, nl0y53qRF(t, c.f))
		res, err := IntegrateNonlinear(num, den, D, "t")
		if err == nil {
			t.Fatalf("Dt = %s, f = %s: expected a decline, got %+v", c.eta, c.f, res)
		}
		if !errors.Is(err, ErrRischDEUndecided) || !errors.Is(err, ErrNonlinearSpecialsUndecided) {
			t.Fatalf("Dt = %s, f = %s: expected ErrRischDEUndecided and ErrNonlinearSpecialsUndecided, got %v", c.eta, c.f, err)
		}
	}
}

// TestNonlinear0y53q3Variations covers other monomials, numerators with polynomial and proper
// parts, rational parts from Hermite reduction, and logarithmic parts.
func TestNonlinear0y53q3Variations(t *testing.T) {
	for _, c := range []nl0y53qCase{
		// f = D(t^2) + D(log(t^2 + x)) over Dt = t^2 - x (t^2 + x is normal).
		{name: "poly + log, Dt = t^2-x", eta: "t^2 - x", f: "2*t*(t^2 - x) + (2*t*(t^2 - x) + 1)/(t^2 + x)", wantRational: "t^2", wantResidual: "0", wantLogs: 1},
		// Dt = t^2 + t + x: t is normal now, f = Dt/t has the log t.
		{name: "Dt/t, Dt = t^2+t+x", eta: "t^2 + t + x", f: "(t^2 + t + x)/t", wantRational: "0", wantResidual: "0", wantLogs: 1},
		{name: "Dt + x, Dt = t^2+t+x", eta: "t^2 + t + x", f: "t^2 + t + 2*x", wantRational: "t", wantResidual: "x"},
		// D(1/t) = -1 + x/t^2 over Dt = t^2 - x: Hermite part and a residual in k.
		{name: "D(1/t), Dt = t^2-x", eta: "t^2 - x", f: "-1 + x/t^2", wantResidual: ""},
		// Higher degree: Dt = t^3 + x, f = D(t^2) = 2t^4 + 2xt; and f = 3x*t^2*Dt + 1/x.
		{name: "D(t^2), Dt = t^3+x", eta: "t^3 + x", f: "2*t^4 + 2*x*t", wantRational: "t^2", wantResidual: "0"},
		{name: "D(x t^3) + 1/x, Dt = t^3+x", eta: "t^3 + x", f: "t^3 + 3*x*t^2*(t^3 + x) + 1/x", wantRational: "x*t^3", wantResidual: "1/x"},
		// Two special logs: Dt = t^2 + t, f = 2t + 1 = D(t(t+1))/(t(t+1)).
		// Two special logs: Dt = t^2 + t, D(t)/t = t + 1 and D(t+1)/(t+1) = t, so f = 2t + 1 + x has
		// several valid splittings (log(t(t+1)) + x, or 2 log t + x - 1); only the identity is
		// checked.
		{name: "two special logs", eta: "t^2 + t", f: "2*t + 1 + x", wantRational: "0", wantLogs: -1},
	} {
		t.Run(c.name, func(t *testing.T) { nl0y53qRun(t, c) })
	}
}

// TestNonlinear0y53q3UncertifiedCorollaryDeclines: a reduced remainder of degree in (0, δ) is
// non-elementary only under Corollary 5.11.1 (S^irr = ∅), which is not certified: decline.
func TestNonlinear0y53q3UncertifiedCorollaryDeclines(t *testing.T) {
	for _, c := range []struct{ eta, f string }{
		{"t^2 - x", "t"},
		{"x - t^2", "t + 1/x"},
		{"t^3 + x", "t^2"},
		{"t^2 + t", "x*t"},
	} {
		D := nl0y53qD(t, c.eta)
		num, den := nl0y53qFrac(t, nl0y53qRF(t, c.f))
		res, err := IntegrateNonlinear(num, den, D, "t")
		if err == nil {
			t.Fatalf("Dt = %s, f = %s: expected a decline, got %+v", c.eta, c.f, res)
		}
		if !errors.Is(err, ErrRischDEUndecided) {
			t.Fatalf("Dt = %s, f = %s: expected ErrRischDEUndecided, got %v", c.eta, c.f, err)
		}
		pr, perr := IntegrateNonlinearPolynomial(num, D, "t")
		if den.Degree() == 0 && (perr == nil || !errors.Is(perr, ErrRischDEUndecided)) {
			t.Fatalf("IntegrateNonlinearPolynomial(Dt = %s, %s): expected a decline, got %+v err=%v", c.eta, c.f, pr, perr)
		}
	}
}

// TestNonlinear0y53q3ResidueNegativeKeepsVerdict: beta = 0 from ResidueReduce is Theorem 5.6.1
// (ii), a proof for any monomial, and stays a negative. 1/(t^2 + x) over Dt = t^2 - x has the
// Rothstein-Trager resultant with non-constant roots.
func TestNonlinear0y53q3ResidueNegativeKeepsVerdict(t *testing.T) {
	D := nl0y53qD(t, "t^2 - x")
	num, den := nl0y53qFrac(t, nl0y53qRF(t, "1/(t^2 + x)"))
	res, err := IntegrateNonlinear(num, den, D, "t")
	if err != nil {
		t.Fatalf("expected a decided negative, got %v", err)
	}
	if res.IsElementary {
		t.Fatalf("expected IsElementary = false (ResidueReduce beta = 0), got %+v", res)
	}
}

// TestNonlinear0y53q3WrapperIntegratesResidualInK runs Integrate on a tower whose top monomial
// is nonlinear: the residual in k is integrated in k and the whole answer verified.
func TestNonlinear0y53q3WrapperIntegratesResidualInK(t *testing.T) {
	field := NewDifferentialField("x")
	eta := nl0y53qRF(t, "t^2 - x")
	field.DerivOp.VarDeriv["t"] = eta
	field.Extensions = append(field.Extensions, &Extension{Var: "t", Type: ExtensionBase, Deriv: eta})
	f := nl0y53qRF(t, "t^2 - x + 1/x")
	num, den := nl0y53qFrac(t, f)
	res, err := integrateNonlinearWrapper(num, den, field, "t")
	if err != nil {
		t.Fatalf("integrateNonlinearWrapper: %v", err)
	}
	if !res.IsElementary {
		t.Fatalf("expected elementary, got %+v", res)
	}
	g, err := polyOverFieldFracToRationalFuncMultivariate(res.RationalPartNum, res.RationalPartDen)
	if err != nil {
		t.Fatalf("g: %v", err)
	}
	lNum, lDen, err := differentiateLogParts(res.LogParts, field.DerivOp)
	if err != nil {
		t.Fatalf("D(logs): %v", err)
	}
	dl, _ := polyOverFieldFracToRationalFuncMultivariate(lNum, lDen)
	if diff := f.Sub(field.DerivOp.DerivRationalFunc(g)).Sub(dl).Simplify(); !diff.IsZero() {
		t.Fatalf("f - D(answer) = %v (g = %v, logs = %v)", diff, g, res.LogParts)
	}
}

// TestNonlinear0y53q3WrapperDoesNotLiftKNegative: k = Q(x, L), L = log(x), and
// Dt = -(t^2 + t)/L, i.e. t = 1/(theta - 1) with theta = exp(li(x)). f = 1/L ∈ k has no
// elementary integral over k, but ∫ f = log(1 + 1/t) is elementary over k(t): t and t + 1 are
// special, so Corollary 5.11.1's lifting does not apply. The wrapper must decline, never report
// "not elementary".
func TestNonlinear0y53q3WrapperDoesNotLiftKNegative(t *testing.T) {
	field := NewDifferentialField("x")
	if err := field.AddLogExtension(NewRationalFunc(NewPolyVar("x"), polyOne), "L"); err != nil {
		t.Fatalf("log extension: %v", err)
	}
	eta := nl0y53qRF(t, "-(t^2 + t)/L")
	field.DerivOp.VarDeriv["t"] = eta
	field.Extensions = append(field.Extensions, &Extension{Var: "t", Type: ExtensionBase, Deriv: eta})

	// The witness: D(log(1 + 1/t)) = D(log(t + 1) - log t) = Dt/(t+1) - Dt/t = 1/L.
	witness := eta.Div(nl0y53qRF(t, "t + 1")).Sub(eta.Div(nl0y53qRF(t, "t"))).Simplify()
	if diff := witness.Sub(nl0y53qRF(t, "1/L")).Simplify(); !diff.IsZero() {
		t.Fatalf("bad test data: %v", diff)
	}

	num := NewPolyOverFieldConst(nl0y53qRF(t, "1/L"))
	den := NewPolyOverFieldConst(rationalOne)
	res, err := integrateNonlinearWrapper(num, den, field, "t")
	if err == nil {
		if res != nil && !res.IsElementary {
			t.Fatalf("f = 1/L was reported non-elementary over k(t), but log(1 + 1/t) is an antiderivative")
		}
		return // an elementary answer would be fine (and is verified by the core)
	}
	if !errors.Is(err, ErrRischDEUndecided) {
		t.Fatalf("expected a decline wrapping ErrRischDEUndecided, got %v", err)
	}
	if strings.TrimSpace(err.Error()) == "" {
		t.Fatalf("empty decline")
	}
	t.Logf("declined: %v", err)
}
