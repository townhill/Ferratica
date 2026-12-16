package polynomial

import (
	"errors"
	"math/big"
	"testing"
)

// uncertifiedNegativeField builds Q(x)(theta)(y) with theta = exp(x) or log(x) and y² = radicand
// (Ferratica-izv0b).
func uncertifiedNegativeField(t *testing.T, logarithm bool, radicand *RationalFunc) *DifferentialField {
	t.Helper()
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	var err error
	if logarithm {
		err = field.AddLogExtension(x, "theta")
	} else {
		err = field.AddExpExtension(x, "theta")
	}
	if err != nil {
		t.Fatalf("adding theta: %v", err)
	}
	minPoly := NewPolyOverFieldMonomial("y", rationalOne, 2).Sub(NewPolyOverFieldConst(radicand))
	if err := field.AddAlgebraicExtension(minPoly, "y"); err != nil {
		t.Fatalf("adding y: %v", err)
	}
	return field
}

// TestRischDEAlgebraicUncertifiedNegativeIsUndecided: over K = Q(x)(θ)(y), y² = a(θ), the equation
// Dv + f·v = g with f = ±Dy (a coefficient that contains y) goes to a bounded search. Each row is
// built from a solution v, so "no solution" is false; the search not finding v must come back as
// an undecided error, never as HasSolution = false, which callers read as a decision. Before the
// fix the hyperexponential case turned that into a Theorem 5.9.1 certificate for the exact
// derivative d/dx[x·exp(√(x+log x)) + exp(−√(x+log x))/√(x+log x)] (PART3_INVESTIGATION.md §4.3).
func TestRischDEAlgebraicUncertifiedNegativeIsUndecided(t *testing.T) {
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	th := NewRationalFunc(NewPolyVar("theta"), polyOne)
	y := NewRationalFunc(NewPolyVar("y"), polyOne)
	one := rationalOne
	minus := NewRationalConst(big.NewRat(-1, 1))
	cases := []struct {
		name      string
		logarithm bool
		radicand  *RationalFunc
		sign      *RationalFunc // f = sign·Dy
		v         *RationalFunc
	}{
		{"exp, v = x", false, x.Mul(x).Add(th), one, x},
		{"exp, v = y/(1+theta)", false, x.Mul(x).Add(th), one, y.Div(one.Add(th))},
		{"exp, v = 1/(x+y)", false, x.Mul(x).Add(th), one, one.Div(x.Add(y))},
		{"log, v = 1/y", true, x.Add(th), minus, one.Div(y)},
		{"log, v = x", true, x.Add(th), one, x},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			field := uncertifiedNegativeField(t, tc.logarithm, tc.radicand)
			D := field.DerivOp
			f := tc.sign.Mul(D.DerivRationalFunc(y)).Simplify()
			g := D.DerivRationalFunc(tc.v).Add(f.Mul(tc.v)).Simplify()

			res, err := RischDEGeneral(f, g, D, field, "y")
			switch {
			case err != nil:
				if !errors.Is(err, ErrRischDEUndecided) {
					t.Fatalf("RischDEGeneral: want an undecided error, got %v", err)
				}
			case res == nil || !res.HasSolution || res.Y == nil:
				t.Fatalf("RischDEGeneral reported no solution for an equation solved by v = %v", tc.v)
			default:
				residual := D.DerivRationalFunc(res.Y).Add(f.Mul(res.Y)).Sub(g).Simplify()
				if !residual.IsZero() && !IsZeroInField(residual, field) {
					t.Fatalf("returned solution %v has residual %v", res.Y, residual)
				}
			}

			obs, err := RischDEWithObstruction(f, g, D, field, "y")
			if err != nil && errors.Is(err, errRischDEDecidedNoSolution) {
				t.Fatalf("RischDEWithObstruction decided no solution for a solvable equation: %v", err)
			}
			if err == nil && obs != nil && !obs.HasSolution && obs.NoSolutionDecided {
				t.Fatalf("RischDEWithObstruction marked a solvable equation as decided")
			}
		})
	}
}

// TestRischDEAlgebraicCertifiedNegativeStaysDecided is the sibling that must not change: with f
// free of y the quadratic split decides the equation, and its certified negative is still a
// decision. Dv + 2x·v = 1/(θ+1) has no solution in K: v is integral at θ = −1 (a normal,
// unramified place where f is regular), so Dv + f·v cannot have the pole. The others reduce to
// ∫exp(x²), ∫exp(e^x) and ∫exp(x²−x) not lying in Q(x, e^x).
func TestRischDEAlgebraicCertifiedNegativeStaysDecided(t *testing.T) {
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	th := NewRationalFunc(NewPolyVar("theta"), polyOne)
	two := NewRationalConst(big.NewRat(2, 1))
	cases := []struct {
		name string
		f, g *RationalFunc
	}{
		{"pole at a normal place", two.Mul(x), rationalOne.Div(th.Add(rationalOne))},
		{"exp(x^2)", two.Mul(x), rationalOne},
		{"exp(e^x)", th, rationalOne},
		{"exp(x^2-x)", two.Mul(x), rationalOne.Div(th)},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			field := uncertifiedNegativeField(t, false, x.Mul(x).Add(th))
			res, err := RischDEGeneral(tc.f, tc.g, field.DerivOp, field, "y")
			if err != nil {
				t.Fatalf("RischDEGeneral: %v", err)
			}
			if res == nil || res.HasSolution || res.Certificate == nil {
				t.Fatalf("want a certified negative, got %+v", res)
			}
			// The wrapper reports the decision either as its error or, when it also found a
			// logarithmic obstruction, on the result.
			obs, err := RischDEWithObstruction(tc.f, tc.g, field.DerivOp, field, "y")
			decided := err != nil && errors.Is(err, errRischDEDecidedNoSolution) ||
				err == nil && obs != nil && !obs.HasSolution && obs.NoSolutionDecided
			if !decided {
				t.Fatalf("RischDEWithObstruction: want a decided negative, got %+v, %v", obs, err)
			}
		})
	}
}

// TestHyperexpOverRadicalDerivativeGetsNoFalseProof: the integrands are exact derivatives whose
// tower has an exponential above a radical above a monomial. Nothing may report them
// non-elementary, whatever answer the service finally prints.
func TestHyperexpOverRadicalDerivativeGetsNoFalseProof(t *testing.T) {
	for _, expr := range []string{
		// d/dx[x·exp(s) + exp(−s)/s], s = sqrt(x+log x)
		"exp(sqrt(x+log(x)))*(1+x*(1+1/x)/(2*sqrt(x+log(x)))) - exp(-sqrt(x+log(x)))*((1+1/x)/(2*sqrt(x+log(x))))*(1/sqrt(x+log(x))+1/(x+log(x)))",
		// d/dx[x·exp(s) + exp(−s)/s], s = sqrt(x^2+exp(x))
		"exp(sqrt(x^2+exp(x)))*(1+x*(2*x+exp(x))/(2*sqrt(x^2+exp(x)))) - exp(-sqrt(x^2+exp(x)))*((2*x+exp(x))/(2*sqrt(x^2+exp(x))))*(1/sqrt(x^2+exp(x))+1/(x^2+exp(x)))",
	} {
		t.Run(expr[:40], func(t *testing.T) {
			o, err := IntegrateExpr(expr, "x", nil)
			if err != nil || o == nil {
				t.Fatalf("IntegrateExpr: %v", err)
			}
			if o.Status == IntegrationStatusNonElementary || o.Semantics == IntegrationSemanticProvedNonElementary {
				t.Fatalf("an exact derivative was reported non-elementary: %s", o.Formatted)
			}
		})
	}
}
