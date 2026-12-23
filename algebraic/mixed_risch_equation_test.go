package algebraic

import (
	"fmt"
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// mrTestSetting is K = Q(x)(θ)[y]/(y^n − a) with θ = exp(x) or log(x) (Ferratica-a0n0w).
type mrTestSetting struct {
	t     *testing.T
	field *polynomial.DifferentialField
	D     *polynomial.DiffOperator
	ext   *AlgebraicExtension
	n     int
	x, th *polynomial.RationalFunc
}

func mrRat(num, den int64) *polynomial.RationalFunc {
	return polynomial.NewRationalConst(big.NewRat(num, den))
}

func mrVar(name string) *polynomial.RationalFunc {
	return polynomial.NewRationalFunc(polynomial.NewPolyVar(name), polynomial.NewPolyConst(big.NewRat(1, 1)))
}

func newMRTestSetting(t *testing.T, logarithm bool, n int, radicand func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc) *mrTestSetting {
	t.Helper()
	s := &mrTestSetting{t: t, n: n, x: mrVar("x"), th: mrVar("theta")}
	s.field = polynomial.NewDifferentialField("x")
	var err error
	if logarithm {
		err = s.field.AddLogExtension(s.x, "theta")
	} else {
		err = s.field.AddExpExtension(s.x, "theta")
	}
	if err != nil {
		t.Fatalf("adding theta: %v", err)
	}
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), n).
		Sub(polynomial.NewPolyOverFieldConst(radicand(s.x, s.th)))
	if err := s.field.AddAlgebraicExtension(minPoly, "y"); err != nil {
		t.Fatalf("adding y: %v", err)
	}
	s.D = s.field.DerivOp
	s.ext = NewAlgebraicExtension(minPoly, "theta", "y")
	return s
}

// el is Σ coeffs[i]·y^i.
func (s *mrTestSetting) el(coeffs ...*polynomial.RationalFunc) *AlgebraicFunction {
	rep := polynomial.NewPolyOverFieldZero()
	for i, c := range coeffs {
		if c == nil || c.IsZero() {
			continue
		}
		if i == 0 {
			rep = rep.Add(polynomial.NewPolyOverFieldConst(c))
		} else {
			rep = rep.Add(polynomial.NewPolyOverFieldMonomial("y", c, i))
		}
	}
	return NewAlgebraicFunction(rep, s.ext)
}

func (s *mrTestSetting) y() *AlgebraicFunction {
	return s.el(polynomial.NewRationalZero(), polynomial.NewRationalOne())
}

func (s *mrTestSetting) deriv(u *AlgebraicFunction) *AlgebraicFunction {
	s.t.Helper()
	du, err := u.Deriv(s.D)
	if err != nil {
		s.t.Fatalf("derivative: %v", err)
	}
	return du
}

func (s *mrTestSetting) inv(u *AlgebraicFunction) *AlgebraicFunction {
	s.t.Helper()
	w, err := u.Inv()
	if err != nil {
		s.t.Fatalf("inverse: %v", err)
	}
	return w
}

// rhs is v' + f·v.
func (s *mrTestSetting) rhs(f, v *AlgebraicFunction) *AlgebraicFunction {
	return s.deriv(v).Add(f.Mul(v))
}

func (s *mrTestSetting) isZero(u *AlgebraicFunction) bool {
	for _, c := range coeffsFromPoly(u.Rep, s.n) {
		if !c.Simplify().IsZero() {
			return false
		}
	}
	return true
}

// residual is z' + f·z − g.
func (s *mrTestSetting) residual(f, g, z *AlgebraicFunction) *AlgebraicFunction {
	return s.rhs(f, z).Add(g.Scale(mrRat(-1, 1)))
}

func (s *mrTestSetting) requireSolution(name string, f, g *AlgebraicFunction) {
	s.t.Helper()
	out := SolveMixedRischEquation(f, g, s.D, s.field)
	switch {
	case out == nil:
		s.t.Fatalf("%s: nil outcome", name)
	case out.Proof != nil:
		s.t.Fatalf("%s: a solvable equation was PROVED unsolvable: %v", name, out.Proof)
	case out.Solution == nil:
		s.t.Fatalf("%s: declined: %s", name, out.Declined)
	case !s.isZero(s.residual(f, g, out.Solution)):
		s.t.Fatalf("%s: the returned solution %v does not satisfy the equation", name, out.Solution)
	}
}

func (s *mrTestSetting) requireProof(name string, f, g *AlgebraicFunction) *MixedRischCertificate {
	s.t.Helper()
	out := SolveMixedRischEquation(f, g, s.D, s.field)
	if out == nil || out.Proof == nil {
		why := "nil outcome"
		if out != nil {
			why = "declined: " + out.Declined
			if out.Solution != nil {
				why = "solution " + out.Solution.String()
			}
		}
		s.t.Fatalf("%s: expected a proof of no solution, got %s", name, why)
	}
	if out.Proof.Proposition == "" || out.Proof.Place == "" || out.Proof.Statement == "" || len(out.Proof.Checked) == 0 {
		s.t.Fatalf("%s: the certificate is not structured: %+v", name, out.Proof)
	}
	return out.Proof
}

func (s *mrTestSetting) requireDeclined(name string, f, g *AlgebraicFunction, want string) {
	s.t.Helper()
	out := SolveMixedRischEquation(f, g, s.D, s.field)
	if out == nil || out.Proof != nil || out.Solution != nil || out.Declined == "" {
		s.t.Fatalf("%s: expected a decline, got %+v", name, out)
	}
	if want != "" && !strings.Contains(out.Declined, want) {
		s.t.Fatalf("%s: declined for another reason: %q (want %q)", name, out.Declined, want)
	}
}

// The curves of PART3_INVESTIGATION.md §8.
func mrC1(t *testing.T) *mrTestSetting { // y² = x² + θ, θ = exp x
	return newMRTestSetting(t, false, 2, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc { return x.Mul(x).Add(th) })
}

func mrC3(t *testing.T) *mrTestSetting { // y³ = x + θ, θ = exp x
	return newMRTestSetting(t, false, 3, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc { return x.Add(th) })
}

func mrC6(t *testing.T) *mrTestSetting { // y² = x + θ, θ = log x
	return newMRTestSetting(t, true, 2, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc { return x.Add(th) })
}

// TestMixedRischEquationSolvableWithRadicalCoefficient: the solvable equations of
// PART3_INVESTIGATION.md §8.2, each with a coefficient f that contains y.
func TestMixedRischEquationSolvableWithRadicalCoefficient(t *testing.T) {
	one, zero := polynomial.NewRationalOne(), polynomial.NewRationalZero()
	t.Run("C1 f=y' v=x", func(t *testing.T) {
		s := mrC1(t)
		f := s.deriv(s.y())
		s.requireSolution("v = x", f, s.rhs(f, s.el(s.x)))
	})
	t.Run("C1 f=y' v=y/(1+theta)", func(t *testing.T) {
		s := mrC1(t)
		f := s.deriv(s.y())
		s.requireSolution("v = y/(1+θ)", f, s.rhs(f, s.el(zero, one.Div(one.Add(s.th)))))
	})
	t.Run("C1 f=y' v=1/(x+y)", func(t *testing.T) {
		s := mrC1(t)
		f := s.deriv(s.y())
		s.requireSolution("v = 1/(x+y)", f, s.rhs(f, s.inv(s.el(s.x, one))))
	})
	t.Run("C6 f=-y' v=1/y", func(t *testing.T) {
		s := mrC6(t)
		f := s.deriv(s.y()).Scale(mrRat(-1, 1))
		s.requireSolution("v = 1/y", f, s.rhs(f, s.inv(s.y())))
	})
	t.Run("C3 f=y' v=y/(1+x)", func(t *testing.T) {
		s := mrC3(t)
		f := s.deriv(s.y())
		s.requireSolution("v = y/(1+x)", f, s.rhs(f, s.el(zero, one.Div(one.Add(s.x)))))
	})
}

// TestMixedRischEquationProvedUnsolvable: N5 and N7 of PART3_INVESTIGATION.md §8.3, each beside a
// solvable sibling of the same shape (a pole at the same place).
func TestMixedRischEquationProvedUnsolvable(t *testing.T) {
	one, zero := polynomial.NewRationalOne(), polynomial.NewRationalZero()
	t.Run("N5", func(t *testing.T) {
		s := mrC1(t)
		f := s.deriv(s.y())
		cert := s.requireProof("N5", f, s.el(one.Div(s.th.Add(one))))
		if !strings.Contains(cert.Proposition, "Prop 3.3(ii)") {
			t.Fatalf("N5 should rest on Prop 3.3(ii): %v", cert)
		}
		s.requireSolution("sibling v = y/(1+θ)", f, s.rhs(f, s.el(zero, one.Div(one.Add(s.th)))))
		s.requireSolution("sibling v = 1/(1+θ)", f, s.rhs(f, s.el(one.Div(one.Add(s.th)))))
	})
	t.Run("N7", func(t *testing.T) {
		s := mrC6(t)
		f := s.deriv(s.y())
		s.requireProof("N7", f, s.el(one.Div(s.th.Add(one))))
		s.requireSolution("sibling v = 1/(1+θ)", f, s.rhs(f, s.el(one.Div(one.Add(s.th)))))
	})
}

// mrSweepCurve names a curve of the soundness sweep.
type mrSweepCurve struct {
	name      string
	logarithm bool
	n         int
	radicand  func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc
}

func mrSweepCurves() []mrSweepCurve {
	return []mrSweepCurve{
		{"C1 y^2=x^2+th exp", false, 2, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc { return x.Mul(x).Add(th) }},
		{"C3 y^3=x+th exp", false, 3, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc { return x.Add(th) }},
		{"C6 y^2=x+th log", true, 2, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc { return x.Add(th) }},
		{"C2 y^2=th(th+x) exp", false, 2, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc { return th.Mul(th.Add(x)) }},
		{"C4 y^2=th^3+x^2 exp", false, 2, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc { return th.Mul(th).Mul(th).Add(x.Mul(x)) }},
		{"C7 y^2=th(th^2+x) exp", false, 2, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc { return th.Mul(th.Mul(th).Add(x)) }},
		{"C8 y^3=th(th+x) exp", false, 3, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc { return th.Mul(th.Add(x)) }},
		{"C9 y^3=th^2+x log", true, 3, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc { return th.Mul(th).Add(x) }},
		{"C10 y^2=th^3+x log", true, 2, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc { return th.Mul(th).Mul(th).Add(x) }},
		{"C11 y^2=x*th+1 exp", false, 2, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc {
			return x.Mul(th).Add(polynomial.NewRationalOne())
		}},
	}
}

// mrSweepCoefficients is the pool the sweep draws coordinates from.
func mrSweepCoefficients(x, th *polynomial.RationalFunc) []*polynomial.RationalFunc {
	one := polynomial.NewRationalOne()
	return []*polynomial.RationalFunc{
		polynomial.NewRationalZero(), one, x, one.Div(x), th, one.Div(th), one.Div(one.Add(th)),
		x.Div(th.Add(x)), th.Mul(th), one.Div(x.Add(one)), one.Div(th.Add(one).Mul(th.Add(one))),
		th.Div(x), x.Mul(x).Sub(th), one.Div(th.Mul(th)), mrRat(1, 2), x.Mul(th),
	}
}

// TestMixedRischEquationSoundnessSweep builds solvable equations g = v' + f·v on ten curves, with
// f drawn from coefficients with and without y, and requires that none is ever PROVED
// unsolvable. Solved and declined rows are both acceptable; a returned solution must verify.
func TestMixedRischEquationSoundnessSweep(t *testing.T) {
	// A fixed linear congruential sequence: the sweep is the same on every run.
	state := uint64(20261212)
	next := func(n int) int {
		state = state*6364136223846793005 + 1442695040888963407
		return int((state >> 33) % uint64(n))
	}
	total, solved, declined := 0, 0, 0
	perCurve := map[string][2]int{}
	for _, cv := range mrSweepCurves() {
		for round := 0; round < 24; round++ {
			s := newMRTestSetting(t, cv.logarithm, cv.n, cv.radicand)
			pool := mrSweepCoefficients(s.x, s.th)
			pick := func() *AlgebraicFunction {
				cs := make([]*polynomial.RationalFunc, s.n)
				for i := range cs {
					cs[i] = pool[next(len(pool))]
				}
				return s.el(cs...)
			}
			v := pick()
			if s.isZero(v) {
				v = s.el(s.x)
			}
			if next(5) == 0 {
				// A pole along a non-rational divisor: 1/(c + y) for a simple c.
				v = s.inv(s.el([]*polynomial.RationalFunc{s.x, polynomial.NewRationalOne(), s.th}[next(3)], polynomial.NewRationalOne()))
			}
			dy := s.deriv(s.y())
			var f *AlgebraicFunction
			switch next(8) {
			case 0:
				f = dy
			case 1:
				f = dy.Scale(mrRat(-1, 1))
			case 2:
				f = dy.Scale(mrRat(2, 1))
			case 3:
				f = s.y()
			case 4:
				f = pick()
			case 5:
				f = s.el(pool[next(len(pool))])
			case 6:
				f = dy.Add(s.el(pool[next(len(pool))]))
			default:
				f = s.deriv(pick())
			}
			g := s.rhs(f, v)
			out := SolveMixedRischEquation(f, g, s.D, s.field)
			total++
			switch {
			case out == nil:
				t.Fatalf("%s round %d: nil outcome", cv.name, round)
			case out.Proof != nil:
				t.Fatalf("%s round %d: SOLVABLE equation proved unsolvable.\n f = %v\n v = %v\n certificate: %v", cv.name, round, f, v, out.Proof)
			case out.Solution != nil:
				if !s.isZero(s.residual(f, g, out.Solution)) {
					t.Fatalf("%s round %d: returned solution does not verify", cv.name, round)
				}
				solved++
				c := perCurve[cv.name]
				c[0]++
				perCurve[cv.name] = c
			default:
				declined++
				c := perCurve[cv.name]
				c[1]++
				perCurve[cv.name] = c
			}
		}
	}
	for _, cv := range mrSweepCurves() {
		t.Logf("%-24s solved %2d declined %2d", cv.name, perCurve[cv.name][0], perCurve[cv.name][1])
	}
	t.Logf("sweep: %d solvable equations, %d solved, %d declined, 0 proved unsolvable", total, solved, declined)
	if total < 200 {
		t.Fatalf("the sweep ran only %d equations", total)
	}
	if solved < total/4 {
		t.Fatalf("only %d of %d solvable equations were solved: the sweep does not exercise the solver", solved, total)
	}
}

// TestMixedRischEquationExceptionalExponents: solutions whose pole is NOT visible in g, so that the
// bound must come from the exceptional case of a proposition: Prop 3.4(iii) at θ = 0 and at θ = ∞
// (μ of Def 3.2) and Prop 3.5 at θ = ∞ (μ of Def 3.1). In each row the homogeneous equation has no
// solution in K, so the pole cannot be avoided.
func TestMixedRischEquationExceptionalExponents(t *testing.T) {
	one := polynomial.NewRationalOne()
	t.Run("exp, pole at theta=0, g regular", func(t *testing.T) {
		s := mrC1(t)
		f := s.el(one.Add(s.th)) // f(0) = 1 = η': μ = 1
		g := s.rhs(f, s.el(one.Div(s.th)))
		if !s.isZero(g.Add(s.el(mrRat(-1, 1)))) {
			t.Fatalf("construction: g should be 1, got %v", g)
		}
		s.requireSolution("z = 1/θ", f, g)
	})
	t.Run("exp, pole at infinity, g regular", func(t *testing.T) {
		s := mrC1(t)
		f := s.el(mrRat(-1, 1).Sub(one.Div(s.th))) // f(∞) = −1: z ~ θ
		s.requireSolution("z = θ", f, s.rhs(f, s.el(s.th)))
	})
	t.Run("exp, ramified theta=0, half-integer exponent", func(t *testing.T) {
		// y² = θ(θ²+x): z = y/θ has order −1 at the one place above θ = 0. With
		// f = (x−1)/(2x) + θ the leading terms cancel there (−f(0) − (1/2)·x'/x = −1/2 = (α/2)·η'),
		// so g = z' + f·z is regular at θ = 0 and the pole must come from Prop 3.4(iii) at index 2.
		s := newMRTestSetting(t, false, 2, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc { return th.Mul(th.Mul(th).Add(x)) })
		v := s.el(polynomial.NewRationalZero(), one.Div(s.th))
		f := s.el(s.x.Sub(one).Div(mrRat(2, 1).Mul(s.x)).Add(s.th))
		g := s.rhs(f, v)
		p, why := newMixedRischProblem(f, g, s.D, s.field)
		if p == nil {
			t.Fatalf("setup: %s", why)
		}
		if ord, _, ok := p.minOrderAtZero(p.g, false, 2, 1); !ok || ord < 0 {
			t.Fatalf("construction: g should be regular at θ = 0, order %d", ord)
		}
		s.requireSolution("z = y/θ", f, g)
	})
	t.Run("ramified normal place with a true pole of f: never a proof", func(t *testing.T) {
		// z = 1/y solves z' + (y'/y + θ)·z = θ/y; y'/y has order −r at the places above θ² + x,
		// where Prop 3.3(iii) applies with τ_p(f) = 1.
		s := newMRTestSetting(t, false, 2, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc { return th.Mul(th.Mul(th).Add(x)) })
		v := s.inv(s.y())
		f := s.deriv(s.y()).Mul(v).Add(s.el(s.th))
		s.requireSolution("ramified residue", f, s.rhs(f, v))
	})
	t.Run("no pole at infinity although g vanishes there", func(t *testing.T) {
		// z = x solves z' + (−1/x + 1/y)·z = x/y. E·g vanishes at θ = ∞ while Z = x has order 0
		// there: the bound on the pole order must not drop below 0 (a bound taken as the weight of
		// E·g alone made Z = 0 the only candidate and "proved" this equation unsolvable).
		for _, s := range []*mrTestSetting{mrC1(t), mrC6(t)} {
			f := s.el(mrRat(-1, 1).Div(s.x)).Add(s.inv(s.y()))
			s.requireSolution("z = x", f, s.rhs(f, s.el(s.x)))
		}
	})
	t.Run("log, pole at infinity from mu", func(t *testing.T) {
		s := mrC6(t)
		// f = −2/(xθ) − 1/θ²: the coefficient of θ^(−1) is −2/x = −2·θ', so μ = −2 and z ~ θ².
		f := s.el(mrRat(-2, 1).Div(s.x.Mul(s.th)).Sub(one.Div(s.th.Mul(s.th))))
		g := s.rhs(f, s.el(s.th.Mul(s.th)))
		if !s.isZero(g.Add(s.el(one))) {
			t.Fatalf("construction: g should be −1, got %v", g)
		}
		s.requireSolution("z = θ²", f, g)
	})
	t.Run("normal place, Prop 3.3(iii): scalar residue", func(t *testing.T) {
		// z = 1/(θ+1) solves z' + (θ/(θ+1) + θ + 1)·z = 1: the pole of z comes from τ_p(f) = 1,
		// which must be included even when f lies in the base field.
		s := mrC1(t)
		f := s.el(s.th.Div(s.th.Add(one)).Add(s.th).Add(one))
		g := s.rhs(f, s.el(one.Div(s.th.Add(one))))
		if !s.isZero(g.Add(s.el(mrRat(-1, 1)))) {
			t.Fatalf("construction: g should be 1, got %v", g)
		}
		s.requireSolution("hidden scalar pole", f, g)
	})
}

// TestMixedRischEquationGlobalProofs: negatives that no single place decides. The proof is the
// recursion at infinity followed by the substitution into (R_2). Each is paired with a solvable
// sibling of the same shape.
func TestMixedRischEquationGlobalProofs(t *testing.T) {
	one, zero := polynomial.NewRationalOne(), polynomial.NewRationalZero()
	two := mrRat(2, 1)
	t.Run("C1 f=2x g=1 (integral of exp(x^2))", func(t *testing.T) {
		s := mrC1(t)
		f := s.el(two.Mul(s.x))
		cert := s.requireProof("f = 2x, g = 1", f, s.el(one))
		if !strings.Contains(cert.Proposition, "Part 3") {
			t.Fatalf("expected the Part 3 recursion: %v", cert)
		}
		s.requireSolution("sibling v = x + x·y", f, s.rhs(f, s.el(s.x, s.x)))
	})
	t.Run("C1 f=2x g=1+(y'+2xy) (N2)", func(t *testing.T) {
		s := mrC1(t)
		f := s.el(two.Mul(s.x))
		s.requireProof("N2", f, s.el(one).Add(s.rhs(f, s.y())))
	})
	t.Run("C1 f=2x g=1/theta (N6)", func(t *testing.T) {
		s := mrC1(t)
		f := s.el(two.Mul(s.x))
		s.requireProof("N6", f, s.el(one.Div(s.th)))
		s.requireSolution("sibling v = x/θ", f, s.rhs(f, s.el(s.x.Div(s.th))))
	})
	t.Run("C1 f=theta g=1 (N3, Ei)", func(t *testing.T) {
		s := mrC1(t)
		f := s.el(s.th)
		s.requireProof("N3", f, s.el(one))
		s.requireSolution("sibling v = 1 + y", f, s.rhs(f, s.el(one, one)))
	})
	t.Run("C1 f=y' g=1", func(t *testing.T) {
		s := mrC1(t)
		f := s.deriv(s.y())
		s.requireProof("f = y', g = 1", f, s.el(one))
		s.requireSolution("sibling v = x + y", f, s.rhs(f, s.el(s.x, one)))
	})
	t.Run("C1 f=y' g=y", func(t *testing.T) {
		s := mrC1(t)
		f := s.deriv(s.y())
		s.requireProof("f = y', g = y", f, s.y())
	})
	t.Run("C4 f=-2y' g=x", func(t *testing.T) {
		s := newMRTestSetting(t, false, 2, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc { return th.Mul(th).Mul(th).Add(x.Mul(x)) })
		f := s.deriv(s.y()).Scale(mrRat(-2, 1))
		s.requireProof("f = −2y', g = x", f, s.el(s.x))
		s.requireSolution("sibling v = x·y", f, s.rhs(f, s.el(zero, s.x)))
	})
	t.Run("C6 f=0 g=theta/(x+1) (dilogarithm)", func(t *testing.T) {
		s := mrC6(t)
		f := s.el(zero)
		s.requireProof("∫ log x/(x+1)", f, s.el(s.th.Div(s.x.Add(one))))
		s.requireSolution("sibling g = θ/x", f, s.el(s.th.Div(s.x)))
	})
	t.Run("C6 f=y' g=1", func(t *testing.T) {
		s := mrC6(t)
		f := s.deriv(s.y())
		s.requireProof("f = y', g = 1", f, s.el(one))
		s.requireSolution("sibling v = x", f, s.rhs(f, s.el(s.x)))
	})
	t.Run("C9 cube root, log: f=y' g=1", func(t *testing.T) {
		s := newMRTestSetting(t, true, 3, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc { return th.Mul(th).Add(x) })
		f := s.deriv(s.y())
		s.requireProof("f = y', g = 1", f, s.el(one))
		s.requireSolution("sibling v = y²/x", f, s.rhs(f, s.el(zero, zero, one.Div(s.x))))
	})
}

// TestMixedRischEquationLocalAndGlobalProofsAgree: N5 and N7 are decided by the local obstruction.
// The recursion at infinity, run on the same equations without it, must reach the same verdict.
func TestMixedRischEquationLocalAndGlobalProofsAgree(t *testing.T) {
	one := polynomial.NewRationalOne()
	for _, s := range []*mrTestSetting{mrC1(t), mrC6(t)} {
		f := s.deriv(s.y())
		g := s.el(one.Div(s.th.Add(one)))
		p, why := newMixedRischProblem(f, g, s.D, s.field)
		if p == nil {
			t.Fatalf("setup: %s", why)
		}
		if p.localObstruction() == nil {
			t.Fatalf("the local obstruction should decide this equation")
		}
		E, why := p.denominatorBound()
		if E == nil {
			t.Fatalf("denominator: %s", why)
		}
		out := p.solveIntegralEquation(E)
		if out == nil || out.Proof == nil {
			t.Fatalf("the recursion did not confirm the local proof: %+v", out)
		}
	}
}

// TestMixedRischEquationSubstitutionStep is the counterexample of PART3_INVESTIGATION.md §6.6 to
// the "if and only if" of Bronstein 1990, p.165: over k(θ) itself (n = 1), θ = exp x,
// z' + z/(θ+1) = 1 with D = θ gives (R_2): Z' − (θ/(θ+1))·Z = θ. The conditions at infinity leave
// the family Z = (c·x + d)·θ + c·x + c + d for the right side c·θ, and only the substitution into
// (R_2) shows that no member has c = 1.
func TestMixedRischEquationSubstitutionStep(t *testing.T) {
	field := polynomial.NewDifferentialField("x")
	x, th := mrVar("x"), mrVar("theta")
	if err := field.AddExpExtension(x, "theta"); err != nil {
		t.Fatalf("adding theta: %v", err)
	}
	one := polynomial.NewRationalOne()
	cv := &mrCurve{n: 1, d: 0, x: "x", theta: "theta", isExp: true, a: one, lam: polynomial.NewRationalZero(),
		etaPrime: one, D: field.DerivOp, baseField: polynomial.NewDifferentialField("x")}
	F := mrElem{one.Div(th.Add(one)).Sub(one).Simplify()} // f − D'/D
	G := mrElem{th}
	gens, incomplete, declined := cv.eliminate(F, G, 1)
	if declined != "" || incomplete != "" {
		t.Fatalf("the recursion did not run completely: %q %q", declined, incomplete)
	}
	// The printed conditions are satisfiable: some member of the family has λ = 1.
	withRightSide := false
	for _, gen := range gens {
		if gen.lambda.Sign() != 0 {
			withRightSide = true
		}
	}
	if len(gens) != 2 || !withRightSide {
		t.Fatalf("expected the two-parameter family of §6.6 with a member for the right side, got %d generators", len(gens))
	}
	Z, found, declined := cv.combine(gens, F, G)
	if declined != "" {
		t.Fatalf("substitution declined: %s", declined)
	}
	if found {
		t.Fatalf("the substitution step accepted Z = %v, but z' + z/(θ+1) = 1 has no solution in Q(x)(θ)", Z)
	}
	// Control: with the right side of a true solution the same steps find it. Z = θ solves
	// Z' − (θ/(θ+1))·Z = θ − θ²/(θ+1) = θ/(θ+1).
	G2 := mrElem{th.Div(th.Add(one))}
	gens2, incomplete, declined := cv.eliminate(F, G2, 1)
	if declined != "" || incomplete != "" {
		t.Fatalf("control: the recursion did not run completely: %q %q", declined, incomplete)
	}
	Z2, found, _ := cv.combine(gens2, F, G2)
	if !found || !cv.isZero(cv.sub(cv.add(cv.deriv(Z2), cv.mul(F, Z2)), G2)) {
		t.Fatalf("control: the solvable equation was not solved (found = %v, Z = %v)", found, Z2)
	}
}

// TestMixedRischEquationDeclines: each documented decline returns Declined, never a verdict.
func TestMixedRischEquationDeclines(t *testing.T) {
	one := polynomial.NewRationalOne()
	t.Run("parameter in the radicand", func(t *testing.T) {
		s := newMRTestSetting(t, false, 2, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc { return x.Mul(mrVar("b")).Add(th) })
		s.requireDeclined("k is not Q(x)", s.deriv(s.y()), s.el(one), "")
	})
	t.Run("two monomials below the radical", func(t *testing.T) {
		field := polynomial.NewDifferentialField("x")
		x, th := mrVar("x"), mrVar("theta")
		if err := field.AddExpExtension(x, "theta"); err != nil {
			t.Fatal(err)
		}
		if err := field.AddLogExtension(x, "ell"); err != nil {
			t.Fatal(err)
		}
		minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 2).Sub(polynomial.NewPolyOverFieldConst(x.Add(th)))
		if err := field.AddAlgebraicExtension(minPoly, "y"); err != nil {
			t.Fatal(err)
		}
		ext := NewAlgebraicExtension(minPoly, "theta", "y")
		y := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", one, 1), ext)
		out := SolveMixedRischEquation(y, NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(one), ext), field.DerivOp, field)
		if out == nil || out.Proof != nil || out.Solution != nil || out.Declined == "" {
			t.Fatalf("expected a decline, got %+v", out)
		}
	})
}

// mrRationalFuncOf reads an element of K as a rational function in x, θ, y.
func mrRationalFuncOf(t *testing.T, u *AlgebraicFunction) *polynomial.RationalFunc {
	t.Helper()
	r, err := polynomial.PolyOverFieldToRationalFuncMultivariate(u.Rep)
	if err != nil {
		t.Fatalf("converting %v: %v", u, err)
	}
	return r
}

// TestMixedRischEquationWiredIntoRischDEGeneral: polynomial.RischDEGeneral over the algebraic top
// generator reaches the Part 3 solver through the registered hook. A solvable equation with y in f
// comes back solved (before, an uncertified negative), a proved negative comes back as
// HasSolution = false WITH a certificate, and a decline stays an undecided error.
func TestMixedRischEquationWiredIntoRischDEGeneral(t *testing.T) {
	one := polynomial.NewRationalOne()
	t.Run("solved", func(t *testing.T) {
		for _, s := range []*mrTestSetting{mrC1(t), mrC6(t), mrC3(t)} {
			f := s.deriv(s.y())
			g := s.rhs(f, s.el(s.x))
			res, err := polynomial.RischDEGeneral(mrRationalFuncOf(t, f), mrRationalFuncOf(t, g), s.D, s.field, "y")
			if err != nil || res == nil || !res.HasSolution || res.Y == nil {
				t.Fatalf("expected a solution, got %+v, %v", res, err)
			}
			if !s.D.DerivRationalFunc(res.Y).Add(mrRationalFuncOf(t, f).Mul(res.Y)).Sub(mrRationalFuncOf(t, g)).Simplify().IsZero() {
				// The residual is zero modulo y^n − a; reduce it in K.
				zAF := NewAlgebraicFunction(polynomial.RationalFuncToPolyOverField(res.Y, "y"), s.ext)
				if !s.isZero(s.residual(f, g, zAF)) {
					t.Fatalf("the solution %v does not satisfy the equation", res.Y)
				}
			}
		}
	})
	t.Run("proved", func(t *testing.T) {
		for _, s := range []*mrTestSetting{mrC1(t), mrC6(t)} {
			f := s.deriv(s.y())
			for _, g := range []*AlgebraicFunction{s.el(one.Div(s.th.Add(one))), s.el(one)} {
				res, err := polynomial.RischDEGeneral(mrRationalFuncOf(t, f), mrRationalFuncOf(t, g), s.D, s.field, "y")
				if err != nil || res == nil || res.HasSolution || res.Certificate == nil {
					t.Fatalf("expected a certified negative, got %+v, %v", res, err)
				}
				if !strings.Contains(res.Certificate.String(), "Bronstein 1990") {
					t.Fatalf("the certificate does not name its source: %v", res.Certificate)
				}
			}
		}
	})
	t.Run("coupled cubic proved", func(t *testing.T) {
		s := newMRTestSetting(t, false, 3, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc { return th.Mul(th.Mul(th).Add(x)) })
		f := s.y().Scale(mrRat(4, 1).Div(s.th))
		res, err := polynomial.RischDEGeneral(mrRationalFuncOf(t, f), mrRationalFuncOf(t, s.el(one)), s.D, s.field, "y")
		if err != nil || res == nil || res.HasSolution || res.Certificate == nil || !strings.Contains(res.Certificate.String(), "W(Z) ≤ 0") {
			t.Fatalf("expected a certified negative with bound zero, got %+v, %v", res, err)
		}
	})
	t.Run("coupled cubic at genuine weight 54", func(t *testing.T) {
		s := newMRTestSetting(t, false, 3, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc { return th.Mul(th.Mul(th).Add(x)) })
		f := s.y().Scale(mrRat(-18, 1).Div(s.th))
		res, err := polynomial.RischDEGeneral(mrRationalFuncOf(t, f), mrRationalFuncOf(t, s.el(one)), s.D, s.field, "y")
		if err != nil || res == nil || res.HasSolution || res.Certificate == nil || !strings.Contains(res.Certificate.String(), "W(Z) ≤ 54") {
			t.Fatalf("expected a certified negative at weight 54, got %+v, %v", res, err)
		}
	})
	t.Run("declined stays undecided", func(t *testing.T) {
		s := newMRTestSetting(t, false, 2, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc { return th.Add(x.Mul(mrVar("b"))) })
		f := s.y()
		s.requireDeclined("parameter outside the base field", f, s.el(one), "")
		res, err := polynomial.RischDEGeneral(mrRationalFuncOf(t, f), mrRationalFuncOf(t, s.el(one)), s.D, s.field, "y")
		if err == nil && res != nil && !res.HasSolution {
			t.Fatalf("a declined equation was decided: %v", res.Certificate)
		}
	})
	t.Run("f free of y is not routed here", func(t *testing.T) {
		s := mrC1(t)
		f := s.el(mrRat(2, 1).Mul(s.x))
		res, err := polynomial.RischDEGeneral(mrRationalFuncOf(t, f), mrRationalFuncOf(t, s.el(one)), s.D, s.field, "y")
		if err != nil || res == nil || res.HasSolution || res.Certificate == nil {
			t.Fatalf("expected the certified split negative, got %+v, %v", res, err)
		}
		if strings.Contains(res.Certificate.String(), "Part 3") {
			t.Fatalf("an equation with f free of y went to the Part 3 solver: %v", res.Certificate)
		}
	})
}

// TestMixedRischEquationEndToEnd: integrands whose top monomial is an exponential of a radical over
// Q(x)(θ). The exact derivative of §4.3 must never be reported non-elementary.
func TestMixedRischEquationEndToEnd(t *testing.T) {
	t.Run("exact derivative is not proved non-elementary", func(t *testing.T) {
		// d/dx [x·exp(s) + exp(−s)/s], s = sqrt(x + log x).
		integrand := "exp(sqrt(x+log(x)))*(1 + x*(1+1/x)/(2*sqrt(x+log(x)))) + exp(-sqrt(x+log(x)))*(-(1+1/x)/(2*(x+log(x))) - (1+1/x)/(2*(x+log(x))^(3/2)))"
		out, err := polynomial.IntegrateExpr(integrand, "x", nil)
		if err != nil {
			t.Logf("IntegrateExpr error (not a verdict): %v", err)
			return
		}
		if out == nil {
			t.Fatalf("nil outcome")
		}
		t.Logf("status %v, semantics %v, result %q", out.Status, out.Semantics, out.Formatted)
		if out.Semantics == polynomial.IntegrationSemanticProvedNonElementary {
			t.Fatalf("an exact derivative was reported non-elementary")
		}
	})
	for _, expr := range []string{"exp(sqrt(x^2+exp(x)))/(exp(x)+1)", "exp(sqrt(x^2+exp(x)))/(exp(x)+2)"} {
		t.Run(expr, func(t *testing.T) {
			out, err := polynomial.IntegrateExpr(expr, "x", nil)
			if err != nil || out == nil {
				t.Fatalf("IntegrateExpr: %v", err)
			}
			if out.Semantics != polynomial.IntegrationSemanticProvedNonElementary {
				t.Fatalf("missing public proof: %v %q", out.Semantics, out.Formatted)
			}
			// The core proves it: the coefficient equation Dv + Dy·v = 1/(θ+1) has no solution in K
			// (N5), which IntegrateHyperexponentialPolynomial turns into a certificate.
			res := out.ExactResult
			if res == nil || res.IsElementary || res.NonElementaryCertificate == nil {
				t.Fatalf("the core did not prove non-elementarity: %+v", res)
			}
			if cert := res.NonElementaryCertificate.String(); !strings.Contains(cert, "Prop 3.3(ii)") {
				t.Fatalf("the certificate does not rest on the Part 3 solver: %s", cert)
			}
		})
	}
}

// TestMixedRischEquationHiddenPoleFamily: z = x^k·θ^j·y^i with f = −z'/z + h, so that g = h·z. When
// h vanishes at θ = 0 or at θ = ∞ the pole of z there is not visible in g, and only the μ of
// Props 3.4(iii) / 3.5 bounds it. No row may be proved unsolvable; rows whose f has a true pole at
// a ramified normal place (i ≠ 0) may decline.
func TestMixedRischEquationHiddenPoleFamily(t *testing.T) {
	one := polynomial.NewRationalOne()
	curves := mrSweepCurves()
	total, solved := 0, 0
	for _, idx := range []int{0, 2, 4, 5, 8} { // C1, C6, C4, C7, C10
		cv := curves[idx]
		for j := -2; j <= 2; j++ {
			for i := 0; i < cv.n; i++ {
				for hIdx := 0; hIdx < 3; hIdx++ {
					s := newMRTestSetting(t, cv.logarithm, cv.n, cv.radicand)
					thj := one
					for e := 0; e < j; e++ {
						thj = thj.Mul(s.th)
					}
					for e := 0; e < -j; e++ {
						thj = thj.Div(s.th)
					}
					cs := make([]*polynomial.RationalFunc, cv.n)
					for c := range cs {
						cs[c] = polynomial.NewRationalZero()
					}
					cs[i] = thj.Mul(s.x)
					z := s.el(cs...)
					h := []*AlgebraicFunction{s.el(s.th), s.el(one.Div(s.th)), s.el(s.th.Div(s.th.Mul(s.th).Add(one)))}[hIdx]
					f := s.deriv(z).Mul(s.inv(z)).Scale(mrRat(-1, 1)).Add(h)
					g := h.Mul(z)
					if !s.isZero(s.residual(f, g, z)) {
						t.Fatalf("construction error on %s", cv.name)
					}
					out := SolveMixedRischEquation(f, g, s.D, s.field)
					total++
					switch {
					case out == nil:
						t.Fatalf("nil outcome")
					case out.Proof != nil:
						t.Fatalf("%s, z = x·θ^%d·y^%d, h #%d: SOLVABLE equation proved unsolvable: %v", cv.name, j, i, hIdx, out.Proof)
					case out.Solution != nil:
						if !s.isZero(s.residual(f, g, out.Solution)) {
							t.Fatalf("returned solution does not verify")
						}
						solved++
					case i == 0 && hIdx != 2 && (!cv.logarithm || j >= 0):
						// (h #2 has a pole at θ² + 1, and for a logarithm θ = 0 is a normal place, where
						// −z'/z has a simple pole when j < 0: both are the declined case of Prop 3.3(iii).)
						t.Fatalf("%s, z = x·θ^%d, h #%d: f has no pole at a normal place, yet declined: %s", cv.name, j, hIdx, out.Declined)
					}
				}
			}
		}
	}
	t.Logf("hidden-pole family: %d equations, %d solved, %d declined, 0 proved unsolvable", total, solved, total-solved)
}

// TestMixedRischEquationProofEligibleSweep is the soundness sweep restricted to coefficients f
// without poles at normal places (multiples of y', polynomials in x and θ, their products with y,
// and for an exponential also poles at θ = 0). On most rows every bound is then a proved bound
// (no gap), so a failure to find the solution would be returned as a PROOF. The sweep counts those
// rows and requires that no solvable equation is proved unsolvable.
func TestMixedRischEquationProofEligibleSweep(t *testing.T) {
	state := uint64(977)
	next := func(n int) int {
		state = state*6364136223846793005 + 1442695040888963407
		return int((state >> 33) % uint64(n))
	}
	one := polynomial.NewRationalOne()
	total, solved, eligible := 0, 0, 0
	for _, cv := range mrSweepCurves() {
		for round := 0; round < 26; round++ {
			s := newMRTestSetting(t, cv.logarithm, cv.n, cv.radicand)
			pool := mrSweepCoefficients(s.x, s.th)
			cs := make([]*polynomial.RationalFunc, s.n)
			for i := range cs {
				cs[i] = pool[next(len(pool))]
			}
			v := s.el(cs...)
			if s.isZero(v) {
				v = s.el(s.x)
			}
			if next(6) == 0 {
				v = s.inv(s.el([]*polynomial.RationalFunc{s.x, one, s.th}[next(3)], one))
			}
			regular := []*polynomial.RationalFunc{polynomial.NewRationalZero(), one, s.x, s.th, s.x.Mul(s.th), mrRat(-1, 1), one.Div(s.x), s.th.Mul(s.th), mrRat(-2, 1).Mul(s.x)}
			if !cv.logarithm {
				regular = append(regular, one.Div(s.th), mrRat(3, 1).Div(s.th), s.x.Div(s.th.Mul(s.th)))
			}
			f := s.deriv(s.y()).Scale(mrRat(int64(next(5)-2), 1))
			f = f.Add(s.el(regular[next(len(regular))]))
			if next(3) == 0 {
				f = f.Add(s.y().Scale(regular[next(len(regular))]))
			}
			g := s.rhs(f, v)
			p, why := newMixedRischProblem(f, g, s.D, s.field)
			if p == nil {
				t.Fatalf("%s round %d: setup declined: %s", cv.name, round, why)
			}
			total++
			if s.isZero(g) {
				continue
			}
			if cert := p.localObstruction(); cert != nil {
				t.Fatalf("%s round %d: SOLVABLE equation proved unsolvable by the local obstruction.\n f = %v\n v = %v\n %v", cv.name, round, f, v, cert)
			}
			E, why := p.denominatorBound()
			if E == nil {
				t.Fatalf("%s round %d: denominator declined: %s", cv.name, round, why)
			}
			out := p.solveIntegralEquation(E)
			if len(p.gaps) == 0 {
				eligible++
			}
			switch {
			case out == nil:
				t.Fatalf("nil outcome")
			case out.Proof != nil:
				t.Fatalf("%s round %d: SOLVABLE equation proved unsolvable.\n f = %v\n v = %v\n %v", cv.name, round, f, v, out.Proof)
			case out.Solution != nil:
				if !s.isZero(s.residual(f, g, out.Solution)) {
					t.Fatalf("returned solution does not verify")
				}
				solved++
			case len(p.gaps) == 0:
				t.Logf("%s round %d declined without a gap: %s", cv.name, round, out.Declined)
			}
		}
	}
	t.Logf("proof-eligible sweep: %d solvable equations, %d solved, %d with every bound proved (a miss would have been a proof), 0 proved unsolvable", total, solved, eligible)
	if eligible < total/3 {
		t.Fatalf("only %d of %d rows were proof-eligible: the sweep does not test the proof path", eligible, total)
	}
}

// TestMixedRischEquationHugeExceptionalOrderIsNotAProof: on y² = θ, θ = exp x, the equation
// z' + (−N + 1/y)·z = 1 has the polynomial solution z = Σ a_k·y^k with a_1 = 1 and
// a_(k+1) = (N − k/2)·a_k, of degree 2N in y, for every positive integer N. The exceptional order
// 2N at θ = ∞ comes from μ (Prop 3.4(iii)). When it does not fit a machine integer it must not be
// dropped: with the bound left at 0 the solver certified "no solution" for N = 10^19 (review of
// PR 450). Small N must be solved; orders outside the finite degree range must stay undecided.
func TestMixedRischEquationHugeExceptionalOrderIsNotAProof(t *testing.T) {
	s := newMRTestSetting(t, false, 2, func(_, th *polynomial.RationalFunc) *polynomial.RationalFunc { return th })
	one := s.el(polynomial.NewRationalOne())
	coefficient := func(N *big.Int) *AlgebraicFunction {
		minusN := polynomial.NewRationalConst(new(big.Rat).SetInt(new(big.Int).Neg(N)))
		return s.el(minusN, polynomial.NewRationalOne().Div(s.th)) // 1/y = y/θ
	}
	for _, N := range []int64{1, 2, 3, 5, 30} {
		s.requireSolution(fmt.Sprintf("N = %d", N), coefficient(big.NewInt(N)), one)
	}
	huge := []*big.Int{
		big.NewInt(1 << 29), // 2N = 2^30: the first unrepresentable expansion width
		big.NewInt(1 << 31),
		big.NewInt(1 << 62),
		new(big.Int).Exp(big.NewInt(10), big.NewInt(19), nil), // 2N overflows int64
		new(big.Int).Exp(big.NewInt(10), big.NewInt(40), nil),
	}
	for _, N := range huge {
		out := SolveMixedRischEquation(coefficient(N), one, s.D, s.field)
		if out == nil {
			t.Fatalf("N = %v: nil outcome", N)
		}
		if out.Proof != nil {
			t.Errorf("N = %v: a solvable equation was PROVED unsolvable: %v", N, out.Proof)
		}
		if out.Solution != nil && !s.isZero(s.residual(coefficient(N), one, out.Solution)) {
			t.Errorf("N = %v: the returned solution does not satisfy the equation", N)
		}
	}
}

func TestMixedRischEquationSeveralInfinitePlaces(t *testing.T) {
	one := polynomial.NewRationalOne()
	for _, n := range []int{2, 3} {
		t.Run(fmt.Sprint(n), func(t *testing.T) {
			s := newMRTestSetting(t, false, n, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc {
				return th.Mul(thetaPower("theta", n-1).Add(x))
			})
			f := s.deriv(s.y())
			s.requireSolution("z=x", f, s.rhs(f, s.el(s.x)))
			// θ and y have equal weight, with cancellation on one sheet.
			z := s.el(s.th.Add(s.x), one)
			s.requireSolution("tied leading terms", f, s.rhs(f, z))
			s.requireProof("negative degree", f, s.el(one))
			// F can preserve the weight, with no coupling of the
			// leading equations. Exercise both signs of the scalar part.
			for _, a := range []int64{-1, 0, 2} {
				f := s.y().Scale(s.th.Mul(s.th).Inv()).Add(s.el(mrRat(a, 1)))
				s.requireSolution("diagonal at infinity", f, s.rhs(f, z))
			}
			// The polynomial z = θ − y has a hidden leading term
			// when F=-1. The G term at weight n vanishes.
			f = s.el(mrRat(-1, 1))
			s.requireSolution("homogeneous leading coordinates", f, s.rhs(f, s.el(s.th, one.Neg())))
			s.requireProof("diagonal with no solution", s.el(mrRat(2, 1)), s.y())
			if n == 2 {
				s.requireProof("split regular sheets", s.y().Scale(s.th.Inv()), s.el(one))
			} else {
				s.requireProof("regular cubic orbits", s.y().Scale(s.th.Inv()), s.el(one))
				s.requireProof("quadratic orbit with nonrational leading value", s.y().Scale(mrRat(2, 1).Div(s.th)), s.el(one))
				s.requireProof("coupled cubic rows", s.y().Scale(mrRat(4, 1).Div(s.th)), s.el(one))
			}
		})
	}
}

func TestMixedRischEquationResidueBounds(t *testing.T) {
	one := polynomial.NewRationalOne()
	for _, n := range []int{2, 3} {
		s := newMRTestSetting(t, false, n, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc { return x.Add(th) })
		s.requireProof("irreducible special fibre", s.deriv(s.y()), s.el(one))
		for _, k := range []int{2, 3} {
			// The θ^(-k) pole cancels out of g. Its order comes
			// from the leading equation on the special fibre.
			f := s.el(polynomial.NewRationalFuncFromInt(k), thetaPower("theta", k))
			z := s.el(thetaPower("theta", -k))
			s.requireSolution("hidden special pole", f, s.rhs(f, z))
		}
	}
	partial := newMRTestSetting(t, false, 4, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc { return th.Mul(th).Mul(th.Add(x)) })
	partial.requireProof("partially ramified", partial.deriv(partial.y()), partial.el(one))
	s := mrC1(t)
	P := s.th.Add(mrRat(2, 1))
	s.requireProof("normal pole with negative residue", s.y().Add(s.el(one.Div(P))), s.el(one))
	for _, k := range []int{1, 2, 3} {
		pow := one
		for j := 0; j < k; j++ {
			pow = pow.Mul(P)
		}
		z := s.el(pow.Inv())
		f := s.el(s.th.Mul(polynomial.NewRationalFuncFromInt(k)).Div(P), pow)
		s.requireSolution("hidden normal pole", f, s.rhs(f, z))
	}
}

func TestMixedRischEquationSplitPoleAtInfinity(t *testing.T) {
	for _, l := range []int{1, 2} {
		for _, sign := range []int64{-1, 1} {
			s := newMRTestSetting(t, false, 2, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc {
				u := powRationalFunc(th, l)
				return u.Mul(u.Add(x))
			})
			u := powRationalFunc(s.th, l)
			f := s.deriv(s.el(u, mrRat(sign, 1)))
			// The scalar and radical poles cancel on just one sheet.
			for _, v := range []*AlgebraicFunction{s.el(s.x), s.el(s.th.Mul(s.th).Inv(), s.x.Mul(s.th)), s.el(u, mrRat(-sign, 1))} {
				s.requireSolution("single polar sheet", f, s.rhs(f, v))
			}
			if l == 1 {
				s.requireProof("one regular sheet", f, s.el(polynomial.NewRationalOne()))
			}
			// A constant shift moves the exceptional homogeneous degree.
			f = f.Add(s.el(mrRat(-3, 1)))
			v := s.el(u.Mul(s.th), s.th.Mul(mrRat(-sign, 1)))
			s.requireSolution("shifted equation", f, s.rhs(f, v))
		}
	}
}

func TestMixedRischEquationSplitHomogeneousBound(t *testing.T) {
	// y = ±b(θ+x/2+O(1/θ)). On the positive sheet f tends
	// to −3−Db/b, so the degree-three term disappears from g.
	// On the other sheet v has degree only one and f has degree one.
	for _, b := range []*polynomial.RationalFunc{polynomial.NewRationalOne(), mrVar("x")} {
		s := newMRTestSetting(t, false, 2, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc {
			return b.Mul(b).Mul(th).Mul(th.Add(x))
		})
		a := b.Mul(s.th.Add(s.x.Mul(mrRat(1, 2))))
		dlog := s.D.DerivRationalFunc(b).Div(b)
		f := s.el(a.Sub(mrRat(3, 1)).Sub(dlog), mrRat(-1, 1))
		v := s.el(a, polynomial.NewRationalOne()).Scale(s.th.Mul(s.th))
		s.requireSolution("hidden degree three", f, s.rhs(f, v))
	}
}

func TestMixedRischEquationLaurentModesBelowRadical(t *testing.T) {
	s := newMRTestSetting(t, false, 2, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc { return th.Mul(th.Add(x)) })
	field := polynomial.NewDifferentialField("x")
	if err := field.AddExpExtension(s.x, "theta"); err != nil {
		t.Fatal(err)
	}
	if err := field.AddExpExtension(s.th, "u"); err != nil {
		t.Fatal(err)
	}
	if err := field.AddAlgebraicExtension(s.ext.MinimalPoly, "y"); err != nil {
		t.Fatal(err)
	}
	s.field, s.D = field, field.DerivOp
	u := mrVar("u")
	f := s.deriv(s.y()).Scale(mrRat(-1, 1))
	for _, v := range []*AlgebraicFunction{s.el(s.x.Mul(u)), s.el(u.Inv().Add(s.x), u), s.el(u.Mul(u), s.th.Div(u))} {
		g := s.rhs(f, v)
		res, err := polynomial.RischDEAlgebraic(f.Rep, g.Rep, s.ext.MinimalPoly, "y", s.D, field)
		if err != nil || res == nil || !res.HasSolution || res.Y == nil {
			t.Fatalf("v=%v: %+v %v", v, res, err)
		}
		if !s.isZero(s.residual(f, g, NewAlgebraicFunction(res.Y, s.ext))) {
			t.Fatalf("invalid solution to equation with v=%v", v)
		}
	}
}

// The builder splits exp(θ−y) into exp(θ)/exp(y), introducing a
// Laurent mode between the lower monomial and the radical.
func TestMixedRischEquationSeparatedExponential(t *testing.T) {
	for _, expr := range []string{
		"exp(exp(x)-sqrt(exp(x)*(exp(x)+x)))*(1+x*(exp(x)-(2*exp(x)+x+1)*sqrt(exp(x)*(exp(x)+x))/(2*(exp(x)+x))))",
		"exp(exp(x)-sqrt(exp(x)*(exp(x)+x)))*(exp(-2*x)*((exp(x)-(2*exp(x)+x+1)*sqrt(exp(x)*(exp(x)+x))/(2*(exp(x)+x)))-2))",
	} {
		o := mlcIntegrate(t, expr)
		if o.Status != polynomial.IntegrationStatusSuccess || o.Semantics != polynomial.IntegrationSemanticProvedElementary || o.Certificate == nil || !o.Certificate.Verified {
			t.Errorf("%s: %s %s %+v", expr, o.Semantics, o.Formatted, o.Certificate)
		}
	}
}

func TestMixedRischEquationSplitSpecialFibre(t *testing.T) {
	one := polynomial.NewRationalOne()
	for _, n := range []int{3, 4, 5} {
		s := newMRTestSetting(t, false, n, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc { return powRationalFunc(x, n).Add(th) })
		s.requireProof("reducible fibre", s.deriv(s.y()), s.el(one))
		// On the sheet y=x the pole of z cancels in Dz+fz. On all
		// other sheets the geometric sum in z vanishes at θ=0.
		c := make([]*polynomial.RationalFunc, n)
		for i := range c {
			c[i] = powRationalFunc(s.x, n-1-i).Div(s.th)
		}
		z := s.el(c...)
		f := s.el(mrRat(int64(1-n), 1).Div(s.x), s.x.Inv())
		s.requireSolution("hidden pole on one sheet", f, s.rhs(f, z))
	}
}

func TestMixedRischEquationSpecialLaurentTerms(t *testing.T) {
	// f=(y-x)/θ+2-1/(3x²) has poles at both nonreal sheets,
	// but its constant coefficient at y=x is exactly 2.
	s := newMRTestSetting(t, false, 3, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc { return powRationalFunc(x, 3).Add(th) })
	f := s.el(mrRat(2, 1).Sub(mrRat(1, 3).Div(s.x.Mul(s.x))).Sub(s.x.Div(s.th)), s.th.Inv())
	p, why := newMixedRischProblem(f, s.el(polynomial.NewRationalOne()), s.D, s.field)
	if p == nil {
		t.Fatal(why)
	}
	if q, why := p.specialExponent(); q != 2 || why != "" {
		t.Fatalf("expected hidden order 2, got %d (%s)", q, why)
	}
	// y/θ starts with a pole of order 1/2. The two residues of
	// y²/θ are ±x, and the leading differential terms cancel.
	s = newMRTestSetting(t, false, 4, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc { return th.Mul(th).Mul(th.Add(x.Mul(x))) })
	f = s.el(mrRat(1, 2).Sub(mrRat(1, 2).Div(s.x)).Add(s.th))
	z := s.el(nil, s.th.Inv())
	s.requireSolution("partially ramified hidden order", f, s.rhs(f, z))
}

func TestMixedRischEquationRegularPairInfinity(t *testing.T) {
	for _, n := range []int{2, 4, 6} {
		for _, sign := range []int64{-1, 1} {
			s := newMRTestSetting(t, false, n, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc { return th.Mul(th.Add(x)) })
			c := make([]*polynomial.RationalFunc, n)
			c[n/2] = mrRat(sign, 1).Div(s.th)
			f := s.el(c...)
			// θ-sign*y^(n/2) loses its leading term in Dz+fz.
			c[n/2] = mrRat(-sign, 1)
			c[0] = s.th
			s.requireSolution("hidden leading coefficient", f, s.rhs(f, s.el(c...)))
			s.requireSolution("paired coordinates", f, s.rhs(f, s.el(s.x, s.th)))
		}
	}
}

func TestMixedRischEquationSpecialFibrePublicProof(t *testing.T) {
	for _, expr := range []string{"exp((x^3+exp(x))^(1/3))", "exp((x^4+exp(x))^(1/4))", "exp(x*sqrt(exp(x)*(exp(x)+x))/exp(x))"} {
		o := mlcIntegrate(t, expr)
		if o.Semantics != polynomial.IntegrationSemanticProvedNonElementary {
			t.Errorf("%s: %s %s", expr, o.Semantics, o.Formatted)
		}
	}
}

func TestMixedRischEquationRegularPairPublicSolution(t *testing.T) {
	// θ=e^x, y²=θ(θ+x), H=exp(x y/θ). The logarithmic derivative
	// of H has weight zero. Differentiate z H for two rational z in
	// the curve field, one with a pole at θ=-1 and one at θ=0.
	for _, expr := range []string{
		"(sqrt(exp(x)*(exp(x)+x))/(exp(x)+1))*((2*exp(x)+x+1)/(2*(exp(x)+x))-exp(x)/(exp(x)+1)+(2*exp(x)+3*x-x^2)/(2*sqrt(exp(x)*(exp(x)+x))))*exp(x*sqrt(exp(x)*(exp(x)+x))/exp(x))",
		"(sqrt(exp(x)*(exp(x)+x))/exp(x))*((2*exp(x)+x+1)/(2*(exp(x)+x))-1+(2*exp(x)+3*x-x^2)/(2*sqrt(exp(x)*(exp(x)+x))))*exp(x*sqrt(exp(x)*(exp(x)+x))/exp(x))",
	} {
		o := mlcIntegrate(t, expr)
		if o.Semantics != polynomial.IntegrationSemanticProvedElementary || o.Certificate == nil || !o.Certificate.Verified {
			t.Errorf("%s: %s %s", expr, o.Semantics, o.Formatted)
		}
	}
}

func TestMixedRischEquationRegularOrbits(t *testing.T) {
	for _, expr := range []string{
		"(1/(exp(x)+x))*((3*exp(2*x)+4*x-2*x^2)/(3*((exp(x)*(exp(2*x)+x))^(1/3))^2)-(exp(x)+1)/(exp(x)+x))*exp(x*(exp(x)*(exp(2*x)+x))^(1/3)/exp(x))",
		"(1/(exp(x)+2*x))*((3*exp(2*x)+4*x-2*x^2)/(3*((exp(x)*(exp(2*x)+x))^(1/3))^2)-(exp(x)+2)/(exp(x)+2*x))*exp(x*(exp(x)*(exp(2*x)+x))^(1/3)/exp(x))",
	} {
		o := mlcIntegrate(t, expr)
		if o.Semantics != polynomial.IntegrationSemanticProvedElementary || o.Certificate == nil || !o.Certificate.Verified {
			t.Errorf("%s: %s %s", expr, o.Semantics, o.Formatted)
		}
	}
}

func TestMixedRischHigherNormalPoles(t *testing.T) {
	one := polynomial.NewRationalOne()
	for _, logarithm := range []bool{false, true} {
		for _, n := range []int{2, 3} {
			t.Run(fmt.Sprintf("log=%v/n=%d", logarithm, n), func(t *testing.T) {
				s := newMRTestSetting(t, logarithm, n, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc {
					P := th.Sub(x)
					return one.Add(P.Mul(P))
				})
				P := s.th.Sub(s.x)
				dp := s.D.DerivRationalFunc(P)
				b := one.Div(P.Mul(P))
				// At y=1 only, (y-1)/P² is regular, so τ=2. All other
				// sheets see a double pole. The numerator of z vanishes
				// to order two on precisely those other sheets.
				f := s.el(mrRat(2, 1).Mul(dp).Div(P).Sub(b), b)
				c := make([]*polynomial.RationalFunc, n)
				for i := range c {
					c[i] = b
				}
				z := s.el(c...)
				g := s.rhs(f, z)
				p := mrOrbitProblem(t, s, f, g)
				extra, ok := p.normalExceptionalDenominator()
				if !ok || extra.Degree() != 2 {
					t.Fatalf("lost simple branch: %v, %v", extra, p.gaps)
				}
				s.requireSolution("hidden normal pole", f, g)
				s.requireProof("higher poles on all branches", s.el(b), s.el(one))
				// A separate simple pole at θ+1 must not also inflate P.
				q := s.th.Add(one)
				f = s.el(b.Add(s.D.DerivRationalFunc(q).Div(q)))
				p = mrOrbitProblem(t, s, f, s.el(one))
				extra, ok = p.normalExceptionalDenominator()
				if !ok || extra.Degree() != 1 || !mxRFEqual(extra.Const, one) {
					t.Fatalf("wrong support: %v", extra)
				}
			})
		}
	}
}
