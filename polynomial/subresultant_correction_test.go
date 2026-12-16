package polynomial

import (
	"errors"
	"strings"
	"testing"
)

// Ferratica-gfjwz. Bronstein, Symbolic Integration I, SubResultant algorithm (p. 24): in
// the defective case the resultant is s*c*R_k^m, and c is a Laurent monomial in the leading
// coefficients of the PRS. The correction is now evaluated from its exponents.

// evenPRSCases are pairs whose subresultant PRS in x is defective, because both polynomials are
// polynomials in x^n with n > 1. For those Res_x(A(x^n), B(x^n)) = Res_u(A, B)^n, and the PRS in
// u of the generic pairs below is normal, so the right side never uses the correction.
var evenPRSCases = []struct {
	name string
	a, b string // polynomials in u
	n    int
}{
	{"degrees 3,2 in x^2 (PRS 6,4,2,0)", "a*u^3 + b*u^2 + c*u + d", "e*u^2 + f*u + g", 2},
	{"degrees 2,1 in x^2 (PRS 4,2,0)", "a*u^2 + b*u + c", "d*u + e", 2},
	{"degrees 2,1 in x^3 (PRS 6,3,0)", "a*u^2 + b*u + c", "d*u + e", 3},
	{"degrees 3,1 in x^2 (delta 4)", "a*u^3 + b*u + c", "d*u + e", 2},
	{"degrees 2,2 in x^2 (delta 0)", "a*u^2 + b*u + c", "d*u^2 + e*u + f", 2},
	{"numeric, degrees 4,3 in x^2", "2*u^4 - 3*u^3 + u + 5", "7*u^3 + u^2 - 4", 2},
	{"numeric, degrees 3,2 in x^3", "u^3 + 4*u - 9", "3*u^2 - 2*u + 1", 3},
}

func substitutePower(poly string, n int) string {
	power := "x^2"
	if n == 3 {
		power = "x^3"
	}
	return strings.ReplaceAll(poly, "u", "("+power+")")
}

func TestSubresultantDefectiveCorrectionMatchesPowerIdentity(t *testing.T) {
	field := NewDifferentialField("x")
	for _, tc := range evenPRSCases {
		t.Run(tc.name, func(t *testing.T) {
			Au := parsePolyOverField(t, tc.a, "u")
			Bu := parsePolyOverField(t, tc.b, "u")
			ru, err := ResultantWithField(Au, Bu, NewDifferentialField("u"))
			if err != nil {
				t.Fatal(err)
			}
			want := NewPolyOverFieldConst(rationalOne)
			for i := 0; i < tc.n; i++ {
				want = want.Mul(ru)
			}

			A := parsePolyOverField(t, substitutePower(tc.a, tc.n), "x")
			B := parsePolyOverField(t, substitutePower(tc.b, tc.n), "x")
			prs, err := subresultantPRSWithFieldBudgets(A, B, field, 0, 0, 0, nil, nil, nil)
			if err != nil {
				t.Fatal(err)
			}
			last := len(prs) - 1
			for last > 0 && (prs[last] == nil || prs[last].IsZero()) {
				last--
			}
			if last < 1 || prs[last].Degree() != 0 || prs[last-1].Degree() <= 1 {
				t.Fatalf("fixture drifted: the PRS is not defective")
			}
			got, err := ResultantWithField(A, B, field)
			if err != nil {
				t.Fatal(err)
			}
			if !got.Sub(want).IsZero() {
				t.Fatalf("Res_x = %s, want Res_u^%d = %s", got, tc.n, want)
			}
		})
	}
}

// The products the correction forms stay small. For the degrees 6, 4, 2, 0 the old evaluation
// multiplied out r_1^12 before dividing; s*c*R_k^2 = (r_1*R_k/r_2)^2 needs only products of the
// size of the answer.
func TestSubresultantDefectiveCorrectionStaysUnderASmallCap(t *testing.T) {
	field := NewDifferentialField("x")
	A := parsePolyOverField(t, "a*x^6 + b*x^4 + c*x^2 + d", "x")
	B := parsePolyOverField(t, "e*x^4 + f*x^2 + g", "x")
	exact, err := ResultantWithField(A, B, field)
	if err != nil {
		t.Fatal(err)
	}
	prs, err := subresultantPRSWithFieldBudgets(A, B, field, 0, 0, 0, nil, nil, nil)
	if err != nil {
		t.Fatal(err)
	}
	if len(prs) < 4 || prs[1].Degree() != 4 || prs[2].Degree() != 2 || prs[3].Degree() != 0 {
		t.Fatalf("fixture drifted: want a PRS 6, 4, 2, 0")
	}
	rk := polyOverFieldCoefficientWeight(prs[3], 0)
	r1 := rationalFuncCoefficientWeight(prs[1].LeadingCoeff())
	// (r_1 * R_k)^2 bounds every product of the exponent evaluation.
	limit := (r1 * rk) * (r1 * rk)
	got, err := subresultantResultantFromPRSMetered(prs, limit)
	if err != nil {
		t.Fatalf("cap %d: %v", limit, err)
	}
	if !got.Sub(exact).IsZero() {
		t.Fatalf("metered correction %s differs from the resultant %s", got, exact)
	}
	// The cap still refuses: one below R_k * r_1 cannot form the first product.
	if _, err := subresultantResultantFromPRSMetered(prs, rk*r1-1); !errors.Is(err, ErrCoefficientWorkBudget) {
		t.Fatalf("a cap below the first product must refuse with ErrCoefficientWorkBudget, got %v", err)
	}
}

func TestLeadingCoeffMonomialArithmetic(t *testing.T) {
	a := leadingCoeffMonomial{negative: true, exponents: []int{0, 2, -1}}
	b := leadingCoeffMonomial{negative: true, exponents: []int{0, -2, 3}}
	got := a.mul(b)
	if got.negative || got.exponents[1] != 0 || got.exponents[2] != 2 {
		t.Fatalf("mul: got %+v", got)
	}
	if a.exponents[1] != 2 || !a.negative {
		t.Fatalf("mul changed its receiver: %+v", a)
	}
	odd, even, inverse := a.pow(3), a.pow(2), a.pow(-1)
	if !odd.negative || odd.exponents[1] != 6 || even.negative || even.exponents[2] != -2 {
		t.Fatalf("pow: got %+v and %+v", odd, even)
	}
	if !inverse.negative || inverse.exponents[1] != -2 {
		t.Fatalf("pow(-1): got %+v", inverse)
	}
}
