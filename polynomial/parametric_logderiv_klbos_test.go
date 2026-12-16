package polynomial

import (
	"math/big"
	"os"
	"strings"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
)

// Ferratica-klbos: the RUBI 1.1.3.6 row (e*x)^m*(a+b*x^n)^p*(A+B*x^n)*(c+d*x^n)^q ran for hours
// at ~900 MB/s in the exact core. Its tower is x^n = exp(n*log x) under (e*x)^m, with log(a+b*x^n),
// log(c+d*x^n) and their exponentials above, and the Chapter 6 driver asked two parametric
// logarithmic derivative questions (eq. (6.8), Bronstein p.188) that the coefficient field left
// undecided, each sending it into the historic predicted-denominator searches:
//
//   - RdeSpecialDenomExp (p.190): is -q*D(c+d*t)/(c+d*t) = m*p*D(a+b*t)/(a+b*t) + Dz/z over t = x^n?
//     The residue -q at c+d*t refutes it, but the residue test gave up because eta has a pole (at
//     a+b*t, which alpha does not share);
//   - RdeBoundDegreeExp (p.200): is -(p+q)*n/x = m*(n/x) + Dz/z over k with the hyperexponential
//     top x^m? z = w*(x^m)^j (Sect. 5.12, p.176), so -(p+q)*n/x = m*(n/x) + j*(m'/x) + Dw/w in
//     Q(params)(x), eq. (7.40) of Sect. 7.3 (p.253); the residue sum needs -(p+q)*n in
//     Z + Z*n + Z*m', which no integers give, but there was no descent through a hyperexponential top.

// klbosTower is Q(a,b,c,d,m,n,p,q)(x)(t1, t2, t4, t5): t1 = log(x), t2 = x^m = exp(m*t1),
// t4 = x^n = exp(n*t1), t5 = log(a+b*t4). The variables are named as the field builder names them
// for the RUBI row.
func klbosTower(t *testing.T) *DifferentialField {
	t.Helper()
	field := NewDifferentialField("x")
	if field.DerivOp.ConstantVars == nil {
		field.DerivOp.ConstantVars = map[string]bool{}
	}
	for _, name := range []string{"a", "b", "c", "d", "m", "n", "p", "q"} {
		field.DerivOp.ConstantVars[name] = true
	}
	v := klbosVar
	if err := field.AddLogExtension(v("x"), "t1"); err != nil {
		t.Fatalf("t1 = log(x): %v", err)
	}
	if err := field.AddExpExtension(v("m").Mul(v("t1")), "t2"); err != nil {
		t.Fatalf("t2 = exp(m*t1): %v", err)
	}
	if err := field.AddExpExtension(v("n").Mul(v("t1")), "t4"); err != nil {
		t.Fatalf("t4 = exp(n*t1): %v", err)
	}
	if err := field.AddLogExtension(v("a").Add(v("b").Mul(v("t4"))), "t5"); err != nil {
		t.Fatalf("t5 = log(a+b*t4): %v", err)
	}
	return field
}

func klbosVar(name string) *RationalFunc { return NewRationalFunc(NewPolyVar(name), polyOne) }

func klbosInt(n int64) *RationalFunc { return NewRationalFuncFromInt(int(n)) }

func klbosCoeffField(t *testing.T, field *DifferentialField, above, wantTop string) *rdeCoeffField {
	t.Helper()
	k, _, err := newRDECoeffField(field.DerivOp, field, above, 0)
	if err != nil {
		t.Fatalf("newRDECoeffField(%s): %v", above, err)
	}
	if k.top != wantTop {
		t.Fatalf("coefficient field below %s: top %q, want %q", above, k.top, wantTop)
	}
	return k
}

// (a): a pole of alpha that eta does not share decides the question by its residue alone.
func TestKlbosResidueRefutationIgnoresPolesOnlyEtaHas(t *testing.T) {
	field := klbosTower(t)
	k := klbosCoeffField(t, field, "t5", "t4") // k = Q(params)(x)(t1, t2, t4)
	v := klbosVar
	D := field.DerivOp
	P := v("c").Add(v("d").Mul(v("t4"))) // c + d*x^n
	Q := v("a").Add(v("b").Mul(v("t4"))) // a + b*x^n
	logDer := func(u *RationalFunc) *RationalFunc { return D.DerivRationalFunc(u).Div(u).Simplify() }
	eta := v("p").Mul(logDer(Q)) // D((a+b*x^n)^p)/(a+b*x^n)^p

	for _, tc := range []struct {
		name  string
		alpha *RationalFunc
	}{
		{"residue -q at c+d*x^n", v("q").Neg().Mul(logDer(P))},
		{"residue q/2 at c+d*x^n", v("q").Div(klbosInt(2)).Mul(logDer(P))},
		{"residue p+q at c+d*x^n plus a multiple of eta", v("p").Add(v("q")).Mul(logDer(P)).Add(klbosInt(3).Mul(eta))},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if !k.residuesRefuteLogDerivative(tc.alpha, eta) {
				t.Fatalf("alpha = %v must be refuted as m*eta + Dz/z (eta = %v)", tc.alpha, eta)
			}
			if _, d := k.parametricLogDerivative(tc.alpha, eta); d != rdeDecidedNoSolution {
				t.Fatalf("parametricLogDerivative(%v, %v) = %v, want decided no solution", tc.alpha, eta, d)
			}
		})
	}

	// Controls: integer residues at the unshared pole, and a pole shared with eta, are never refuted.
	t.Run("integer residue 3 at c+d*x^n is a logarithmic derivative", func(t *testing.T) {
		alpha := klbosInt(3).Mul(logDer(P))
		if k.residuesRefuteLogDerivative(alpha, eta) {
			t.Fatal("3*D(c+d*x^n)/(c+d*x^n) = D((c+d*x^n)^3)/(c+d*x^n)^3 was refuted")
		}
		if _, d := k.parametricLogDerivative(alpha, eta); d == rdeDecidedNoSolution {
			t.Fatal("3*D(c+d*x^n)/(c+d*x^n) = 0*eta + Dz/z was decided to have no solution")
		}
	})
	t.Run("integer residue plus a multiple of eta", func(t *testing.T) {
		alpha := klbosInt(-2).Mul(logDer(P)).Add(klbosInt(5).Mul(eta))
		if k.residuesRefuteLogDerivative(alpha, eta) {
			t.Fatal("-2*D(c+d*x^n)/(c+d*x^n) + 5*eta was refuted")
		}
	})
	t.Run("a pole that eta shares is left undecided by the residue test", func(t *testing.T) {
		alpha := v("q").Neg().Mul(logDer(Q))
		if k.residuesRefuteLogDerivative(alpha, eta) {
			t.Fatal("-q*D(a+b*x^n)/(a+b*x^n): m*eta can cancel its residue, the residue test must not decide")
		}
	})
}

// The coprime part is proposed by a gcd and PROVED by res_t(B1, den(eta)) != 0 in the field. Over
// Q(i), gcd(x^2+(1-i)*x-i, x^2+1) read with i as a free symbol is 1, though both vanish at x = i: the
// resultant (i^2+1)*2 = 0 must stop the refutation, because alpha = 1*eta + D(x+1)/(x+1).
func TestKlbosResidueRefutationNeedsTheResultantCertificate(t *testing.T) {
	field := NewDifferentialField("x")
	iPoly := NewPolyVar("i")
	if err := field.AddAlgebraicConstant(iPoly.Mul(iPoly).Add(polyOne), "i", 0); err != nil {
		t.Fatalf("AddAlgebraicConstant: %v", err)
	}
	if field.DerivOp.ConstantVars == nil {
		field.DerivOp.ConstantVars = map[string]bool{}
	}
	field.DerivOp.ConstantVars["q"] = true
	if err := field.AddLogExtension(klbosVar("x"), "t1"); err != nil {
		t.Fatalf("t1 = log(x): %v", err)
	}
	k := klbosCoeffField(t, field, "t1", "x")
	v := klbosVar
	x, i, q := v("x"), v("i"), v("q")
	eta := q.Mul(x.Add(i)).Div(x.Mul(x).Add(rationalOne))             // q*(x+i)/(x^2+1) = q/(x-i)
	alpha := q.Div(x.Sub(i)).Add(rationalOne.Div(x.Add(rationalOne))) // eta + D(x+1)/(x+1)
	if k.residuesRefuteLogDerivative(alpha, eta) {
		t.Fatalf("alpha = %v = 1*eta + D(x+1)/(x+1) was refuted (eta = %v)", alpha, eta)
	}
	if _, d := k.parametricLogDerivative(alpha, eta); d == rdeDecidedNoSolution {
		t.Fatalf("alpha = %v = 1*eta + D(x+1)/(x+1) was decided to have no solution", alpha)
	}
}

// (b): the descent through the hyperexponential top x^m with one more unknown integer.
func TestKlbosParametricLogDerivativeDescendsThroughHyperexponentialTop(t *testing.T) {
	field := klbosTower(t)
	k := klbosCoeffField(t, field, "t4", "t2") // k = Q(params)(x)(t1, t2), t2 = x^m
	v := klbosVar
	x := v("x")
	eta := v("n").Div(x) // D(x^n)/x^n

	for _, tc := range []struct {
		name  string
		alpha *RationalFunc
	}{
		{"-(p+q)*n/x", v("p").Add(v("q")).Mul(v("n")).Neg().Div(x)},
		{"p/x", v("p").Div(x)},
		{"(m*n+1)/x", v("m").Mul(v("n")).Add(rationalOne).Div(x)},
		{"q/(x+1)", v("q").Div(x.Add(rationalOne))},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if _, d := k.parametricLogDerivative(tc.alpha, eta); d != rdeDecidedNoSolution {
				t.Fatalf("is %v = M*(n/x) + Dz/z with z in Q(params)(x, log x, x^m)? got %v, want decided no", tc.alpha, d)
			}
		})
	}

	// Controls: solutions exist, so nothing may refute them.
	for _, tc := range []struct {
		name  string
		alpha *RationalFunc
	}{
		// 2*(n/x) + D(x^3*x^m)/(x^3*x^m)
		{"(2*n+m+3)/x", klbosInt(2).Mul(v("n")).Add(v("m")).Add(klbosInt(3)).Div(x)},
		// -1*(n/x) + D(x^m/(x+1))/(x^m/(x+1))
		{"(m-n)/x - 1/(x+1)", v("m").Sub(v("n")).Div(x).Sub(rationalOne.Div(x.Add(rationalOne)))},
	} {
		t.Run("control "+tc.name, func(t *testing.T) {
			sub, info, ok := k.sub()
			if !ok || info.Type != MonomialTypeHyperexponential {
				t.Fatalf("expected a hyperexponential top over a coefficient field, got ok=%v", ok)
			}
			if sub.refuteParametricLogDerivative(tc.alpha, []*RationalFunc{eta, info.Lambda}) {
				t.Fatalf("%v = M*(n/x) + j*(m/x) + Dw/w has a solution and was refuted", tc.alpha)
			}
			if _, d := k.parametricLogDerivative(tc.alpha, eta); d == rdeDecidedNoSolution {
				t.Fatalf("%v = M*(n/x) + Dz/z has a solution and was decided to have none", tc.alpha)
			}
		})
	}
}

// The base case of the descent, k = Q(params)(x).
func TestKlbosBaseRefutationOfSeveralEtas(t *testing.T) {
	field := klbosTower(t)
	k := klbosCoeffField(t, field, "t1", "x")
	if !k.base {
		t.Fatal("the coefficient field below log(x) must be the base field Q(params)(x)")
	}
	v := klbosVar
	x := v("x")
	etas := []*RationalFunc{v("n").Div(x), v("m").Div(x)}
	if !k.refuteParametricLogDerivative(rationalOne.Div(x.Mul(x)), etas) {
		t.Fatal("1/x^2 is not simple, the eta_i are: no solution")
	}
	if !k.refuteParametricLogDerivative(v("p").Mul(v("n")).Div(x), etas) {
		t.Fatal("residue sum p*n is not in Q + Q*n + Q*m")
	}
	if k.refuteParametricLogDerivative(klbosInt(-4).Mul(v("n")).Add(rationalOne).Div(x), etas) {
		t.Fatal("(1-4*n)/x = -4*(n/x) + D(x)/x has a solution")
	}
	if k.refuteParametricLogDerivative(rationalOne.Div(x.Mul(x)), []*RationalFunc{rationalOne.Div(x.Mul(x))}) {
		t.Fatal("1/x^2 = 1*(1/x^2) + 0 has a solution")
	}
}

func TestKlbosQSpanContains(t *testing.T) {
	v := klbosVar
	one := rationalOne
	for _, tc := range []struct {
		name   string
		target *RationalFunc
		basis  []*RationalFunc
		want   bool
	}{
		{"-(p+q)*n outside 1, n, m", v("p").Add(v("q")).Mul(v("n")).Neg(), []*RationalFunc{one, v("n"), v("m")}, false},
		{"2*n+3 inside 1, n, m", klbosInt(2).Mul(v("n")).Add(klbosInt(3)), []*RationalFunc{one, v("n"), v("m")}, true},
		{"n/(n+1) = 1 - 1/(n+1)", v("n").Div(v("n").Add(one)), []*RationalFunc{one, one.Div(v("n").Add(one))}, true},
		{"n/(n+1) outside 1/(n+1)", v("n").Div(v("n").Add(one)), []*RationalFunc{one.Div(v("n").Add(one))}, false},
		{"zero is in the empty span", rationalZero, nil, true},
		{"1/2 outside the empty span", NewRationalConst(big.NewRat(1, 2)), nil, false},
		{"m*n outside m, n", v("m").Mul(v("n")), []*RationalFunc{v("m"), v("n")}, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got, ok := rdeQSpanContains(tc.target, tc.basis)
			if !ok || got != tc.want {
				t.Fatalf("rdeQSpanContains(%v, %v) = %v, %v; want %v", tc.target, tc.basis, got, ok, tc.want)
			}
		})
	}
}

// End to end: the RUBI row and the siblings that stalled in the same tower now reach the Appell F1
// routes. Each ran without end before (the bare product with (e*x)^m and a symbolic n, the linear
// factor A+B*x^n with or without (e*x)^m, a numeric n with the linear factor). The RUBI row also
// needs the real-axis gate to take its eleven parameters (ihRealAxisMaxNames).
func TestKlbosAppellRowsLeaveTheExactCore(t *testing.T) {
	bound := loadbudget.Scale(4 * time.Minute)
	rows := []struct {
		integrand, expected string
		params              []string
		slow                bool
	}{
		{
			"(e*x)^m*(a+b*x^n)^p*(A+B*x^n)*(c+d*x^n)^q",
			"A*(e*x)^(1+m)*(a+b*x^n)^p*(c+d*x^n)^q*AppellF1((1+m)/n,-p,-q,(1+m+n)/n,-b*x^n/a,-d*x^n/c)/(e*(1+m)*(1+b*x^n/a)^p*(1+d*x^n/c)^q)+B*x^(1+n)*(e*x)^m*(a+b*x^n)^p*(c+d*x^n)^q*AppellF1((1+m+n)/n,-p,-q,(1+m+2*n)/n,-b*x^n/a,-d*x^n/c)/((1+m+n)*(1+b*x^n/a)^p*(1+d*x^n/c)^q)",
			[]string{"A", "B", "a", "b", "c", "d", "e", "m", "n", "p", "q"}, false,
		},
		{"(a+b*x^n)^p*(A+B*x^n)*(c+d*x^n)^q", "", []string{"A", "B", "a", "b", "c", "d", "n", "p", "q"}, false},
		{"x^m*(a+b*x^2)^p*(A+B*x^2)*(c+d*x^2)^q", "", []string{"A", "B", "a", "b", "c", "d", "m", "p", "q"}, false},
		{"(e*x)^m*(a+b*x^n)^p*(c+d*x^n)^q", "", []string{"a", "b", "c", "d", "e", "m", "n", "p", "q"}, true},
		{"(e*x)^m*(c+d*x^n)^q*(a*x^j+b*x^(j+n))^p", "", []string{"a", "b", "c", "d", "e", "j", "m", "n", "p", "q"}, true},
	}
	for _, row := range rows {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			if row.slow && os.Getenv("BL_SLOW_TESTS") == "" {
				t.Skip("BL_SLOW_TESTS=1 runs the slower siblings")
			}
			type outcome struct {
				result string
				err    error
			}
			done := make(chan outcome, 1)
			start := time.Now()
			go func() {
				result, err := IntegrateStringWithParams(row.integrand, "x", row.params)
				done <- outcome{result, err}
			}()
			var got outcome
			select {
			case got = <-done:
			case <-time.After(bound):
				t.Fatalf("%s did not finish within %v", row.integrand, bound)
			}
			if got.err != nil {
				t.Fatalf("%s: %v", row.integrand, got.err)
			}
			t.Logf("%s finished in %v", row.integrand, time.Since(start))
			if IsNoElementaryAnswerOutput(got.result) || !strings.Contains(got.result, "AppellF1") {
				t.Fatalf("%s: expected an Appell F1 antiderivative, got %s", row.integrand, got.result)
			}
			if row.expected == "" {
				if ver := verifyHypergeometricAnswerByComplexAD(row.integrand, got.result, "x"); !ver.Certifies() {
					t.Fatalf("%s: answer not certified: %s (%s)", row.integrand, got.result, ver.Details)
				}
				return
			}
			if !RubiResultEquivalent(row.integrand, "x", got.result, row.expected) {
				t.Fatalf("%s: DIFFER against RUBI; answer %s", row.integrand, got.result)
			}
			if RubiResultEquivalent(row.integrand, "x", "(11/10)*("+got.result+")", row.expected) {
				t.Fatalf("%s: the comparison accepted an 11/10-scaled copy of the answer", row.integrand)
			}
		})
	}
}
