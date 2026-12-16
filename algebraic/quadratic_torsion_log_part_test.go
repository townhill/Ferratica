package algebraic

import (
	"fmt"
	"math/big"
	"strings"
	"testing"

	"ferratica/parser"
	"ferratica/polynomial"
)

// Tests for the torsion log part on quadratic curves and its remainder certificate
// (quadratic_torsion_log_part.go). The target x/((x+1)·√(1+x⁴)) was undecided: its residues ∓1/√2
// sit at P± = (−1, ±√2), [P₋ − P₊] has order 2, and the generator is
// u = (y + √2·(x² + x + 1))/(x + 1)², whose numerator has norm 2(x²+x+1)² − (x⁴+1) = (x+1)⁴. The
// remainder after (1/(2√2))·log u is exactly ½·dx/y, a nonzero holomorphic differential.
//
// The family (αx + β)/((x+1)·√(1+x⁴)) = α/y + (β − α)/((x+1)·y) pins the whole computation, not
// just one row: the residue-free part of 1/((x+1)·y) is ½·dx/y, so the remainder is
// ((α + β)/2)·dx/y. It is zero exactly when β = −α, and (x − 1)/((x+1)·√(1+x⁴)) is indeed elementary,
// = (1/√2)·log u. The involution σ: x ↦ 1/x, y ↦ y/x² explains it: it fixes P±, maps dx/y to
// −dx/y, and maps (x − 1)/((x+1)·y)·dx to itself, so that integrand has no holomorphic component.

// qtFixture builds the integrand's field with the production FieldBuilder, numeric radicals
// promoted to the constant field as the pipeline does, and returns the integrand in K(x)[y].
func qtFixture(t *testing.T, integrand string) (*AlgebraicFunction, *IntegralBasis, *polynomial.DiffOperator, *polynomial.DifferentialField) {
	t.Helper()
	parsed, errs := parser.Parse(integrand)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("%s: parse error: %v", integrand, errs)
	}
	builder := polynomial.NewFieldBuilder("x")
	builder.SetPromoteNumericRadicalsToConstantField(true)
	num, den, err := builder.BuildFraction(parsed)
	if err != nil {
		t.Fatalf("%s: build: %v", integrand, err)
	}
	top := builder.Field.GetTopExtension()
	if top == nil {
		t.Fatalf("%s: no algebraic extension", integrand)
	}
	ext := NewAlgebraicExtension(top.MinimalPoly, "x", top.Var)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("%s: integral basis: %v", integrand, err)
	}
	f, err := rationalToAlgebraicFunction(num, den, ext)
	if err != nil {
		t.Fatalf("%s: convert: %v", integrand, err)
	}
	D := builder.Field.DerivOp
	if D == nil {
		D = polynomial.CreateBaseDiffOperator(ext.BaseVar)
	}
	return f, basis, D, builder.Field
}

// qtHolomorphicMultiple returns c·dx/y as a coefficient, i.e. (c/M)·y on y² = M.
func qtHolomorphicMultiple(t *testing.T, ext *AlgebraicExtension, c *big.Rat) *AlgebraicFunction {
	t.Helper()
	M, ok := extensionRadicand(ext)
	if !ok {
		t.Fatalf("no radicand for %v", ext.MinimalPoly)
	}
	coeff := polynomial.NewRationalFunc(polynomial.NewPolyConst(c), M)
	return NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, coeff, 1), ext)
}

func qtAssertRemainder(t *testing.T, name string, got *AlgebraicFunction, ext *AlgebraicExtension, c *big.Rat) {
	t.Helper()
	want := qtHolomorphicMultiple(t, ext, c)
	diff := got.Add(want.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	if !hIsZeroAlgebraic(diff) {
		t.Fatalf("%s: remainder %v, want %s·dx/y = %v", name, got, c.RatString(), want)
	}
}

func TestQuadraticTorsionLogPart_TargetGeneratorAndRemainder(t *testing.T) {
	const expr = "x/((x+1)*sqrt(1+x^4))"
	f, basis, D, field := qtFixture(t, expr)
	cert, _, why := certifyQuadraticTorsionLogPartRemainder(f, basis, D, field)
	if cert == nil {
		t.Fatalf("%s: declined: %s", expr, why)
	}
	if len(cert.Orbits) != 1 {
		t.Fatalf("%s: %d orbits, want 1: %+v", expr, len(cert.Orbits), cert.Orbits)
	}
	o := cert.Orbits[0]
	if o.Orbit.String() != "2*z^2 - 1" || o.Order != 2 || o.PoleDegree != 1 {
		t.Fatalf("%s: orbit %v order %d pole degree %d, want 2*z^2 - 1, 2, 1", expr, o.Orbit, o.Order, o.PoleDegree)
	}
	// The generator times (x+1)^2 is y + 2z·(x² + x + 1): at z = 1/√2 that is y + √2·(x²+x+1).
	ext := basis.Extension
	xp1 := polynomial.NewPolyVar("x").Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
	xp1sq := polynomial.NewRationalFunc(xp1.Mul(xp1), polynomial.NewPolyConst(big.NewRat(1, 1)))
	N := NewAlgebraicFunction(o.Generator, ext).Scale(xp1sq)
	if N.Rep.String() != "y1 + 2*z*x^2 + 2*z*x + 2*z" {
		t.Fatalf("%s: generator numerator %v, want y1 + 2*z*(x^2 + x + 1)", expr, N.Rep)
	}
	if cert.Holomorphic == nil || cert.Obstruction != nil {
		t.Fatalf("%s: want the holomorphic-remainder proof, got holomorphic=%v obstruction=%v", expr, cert.Holomorphic != nil, cert.Obstruction != nil)
	}
	qtAssertRemainder(t, expr, cert.Remainder, ext, big.NewRat(1, 2))
	if len(cert.LogPart) != 1 || cert.LogPart[0].CoeffPoly == nil || cert.LogPart[0].RootCoeffPoly == nil {
		t.Fatalf("%s: log part %+v, want one RootSum term with coefficient z/4", expr, cert.LogPart)
	}
	if !strings.Contains(cert.Description, "order 2") || len(cert.SourceCitations) == 0 {
		t.Fatalf("%s: certificate lacks its description or sources: %q", expr, cert.Description)
	}
}

// TestQuadraticTorsionLogPart_LinearNumeratorFamily checks the remainder ((α+β)/2)·dx/y over the
// whole family, and that β = −α (elementary) declines instead of giving a verdict.
func TestQuadraticTorsionLogPart_LinearNumeratorFamily(t *testing.T) {
	for _, ab := range [][2]int64{{1, 0}, {0, 1}, {1, 2}, {2, 1}, {3, -1}, {-2, 5}, {1, -1}, {3, -3}, {-1, 1}} {
		a, b := ab[0], ab[1]
		expr := fmt.Sprintf("(%d*x+%d)/((x+1)*sqrt(1+x^4))", a, b)
		t.Run(expr, func(t *testing.T) {
			f, basis, D, field := qtFixture(t, expr)
			cert, _, why := certifyQuadraticTorsionLogPartRemainder(f, basis, D, field)
			if a+b == 0 {
				if cert != nil {
					t.Fatalf("%s is elementary but got a certificate: %s", expr, cert.Description)
				}
				if !strings.Contains(why, "complete") {
					t.Fatalf("%s: declined for the wrong reason %q, want the complete-log-part decline", expr, why)
				}
				return
			}
			if cert == nil {
				t.Fatalf("%s: declined: %s", expr, why)
			}
			qtAssertRemainder(t, expr, cert.Remainder, basis.Extension, big.NewRat(a+b, 2))
		})
	}
}

// TestQuadraticTorsionLogPart_OtherTorsionPoles covers the mirrored pole x = 1 (x ↦ −x is an
// automorphism of y² = x⁴ + 1), the curve y² = x⁴ + 16 (x = 2s carries it to the target), rational
// residues at the Q-points (0, ±1), and a genus-2 curve, where [P₊ − P₋] has order 3 and dx/y is
// still holomorphic.
func TestQuadraticTorsionLogPart_OtherTorsionPoles(t *testing.T) {
	cases := []struct {
		expr   string
		orbits []string
		order  int
		rem    *big.Rat
	}{
		{"x/((x-1)*sqrt(1+x^4))", []string{"2*z^2 - 1"}, 2, big.NewRat(1, 2)},
		{"x/((x+2)*sqrt(x^4+16))", []string{"8*z^2 - 1"}, 2, big.NewRat(1, 2)},
		{"(x+1)/(x*sqrt(x^4+1))", []string{"z - 1", "z + 1"}, 2, big.NewRat(1, 1)},
		{"(x+1)/(x*sqrt(x^6+1))", []string{"z - 1", "z + 1"}, 3, big.NewRat(1, 1)},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			f, basis, D, field := qtFixture(t, tc.expr)
			cert, _, why := certifyQuadraticTorsionLogPartRemainder(f, basis, D, field)
			if cert == nil {
				t.Fatalf("%s: declined: %s", tc.expr, why)
			}
			var got []string
			for _, o := range cert.Orbits {
				got = append(got, o.Orbit.String())
				if o.Order != tc.order {
					t.Fatalf("%s: orbit %v has order %d, want %d", tc.expr, o.Orbit, o.Order, tc.order)
				}
			}
			if strings.Join(got, ",") != strings.Join(tc.orbits, ",") {
				t.Fatalf("%s: orbits %v, want %v", tc.expr, got, tc.orbits)
			}
			qtAssertRemainder(t, tc.expr, cert.Remainder, basis.Extension, tc.rem)
			if cert.Holomorphic == nil {
				t.Fatalf("%s: want the holomorphic-remainder proof", tc.expr)
			}
		})
	}
}

// TestQuadraticTorsionLogPart_DeclinesWithoutAProof pins the declines. None is a verdict.
func TestQuadraticTorsionLogPart_DeclinesWithoutAProof(t *testing.T) {
	cases := []struct {
		name, expr, reason string
	}{
		// [P₋ − P₊] at x = −2 has orders 10 mod 13 and 22 mod 43, which no torsion order reduces to
		// (Trager Cor 6.5): non-torsion, so no generator search runs. The verdict on this row is the
		// finite-place certificate's, not this route's.
		{"non-torsion class", "x/((x+2)*sqrt(1+x^4))", "no torsion order reduces to (Trager Cor 6.5)"},
		{"non-torsion class at x = -3", "x/((x+3)*sqrt(1+x^4))", "no torsion order reduces to (Trager Cor 6.5)"},
		// The class at x = −√2 is non-torsion too, but the route needs Q constants.
		{"algebraic constant", "x/((x+sqrt(2))*sqrt(1+x^4))", "algebraic constants"},
		// An even part has equal residues at P and ι(P); the anti-invariant divisor is not the
		// residue divisor.
		{"even part", "1/(x+1) + x/((x+1)*sqrt(1+x^4))", "not odd"},
		// y^3 = M is not a quadratic model.
		{"cubic model", "x/((x+1)*(1+x^3)^(1/3))", "model"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			f, basis, D, field := qtFixture(t, tc.expr)
			cert, _, why := certifyQuadraticTorsionLogPartRemainder(f, basis, D, field)
			if cert != nil {
				t.Fatalf("%s: unexpected certificate: %s", tc.expr, cert.Description)
			}
			if !strings.Contains(why, tc.reason) {
				t.Fatalf("%s: decline reason %q, want it to mention %q", tc.expr, why, tc.reason)
			}
		})
	}
}

// TestQuadraticTorsionLogPart_DeclineIsMemoized checks that the expensive non-torsion decline is
// recorded, so a second visit to the completion site does not repeat the order search.
func TestQuadraticTorsionLogPart_DeclineIsMemoized(t *testing.T) {
	f, basis, D, field := qtFixture(t, "x/((x+3)*sqrt(1+x^4))")
	key := quadraticTorsionDeclineKey(f, basis, D, field)
	first, _, why := certifyQuadraticTorsionLogPartRemainder(f, basis, D, field)
	if first != nil {
		t.Fatalf("unexpected certificate: %s", first.Description)
	}
	quadraticTorsionDeclineCache.mu.Lock()
	stored, hit := quadraticTorsionDeclineCache.m[key]
	quadraticTorsionDeclineCache.mu.Unlock()
	if !hit || stored != why {
		t.Fatalf("decline not memoized: hit=%v stored=%q why=%q", hit, stored, why)
	}
	if again, _, why2 := certifyQuadraticTorsionLogPartRemainder(f, basis, D, field); again != nil || why2 != why {
		t.Fatalf("memoized decline changed: %v %q", again, why2)
	}
}

// TestQuadraticTorsionLogPart_DeclineCacheSeparatesBases pins the Codex finding on PR #237: the
// route's scope accepts only the basis {1, y}, so the valid basis {1, y+1} of the same ring declines.
// That decline must not be returned for a later call with {1, y} on the same remainder.
func TestQuadraticTorsionLogPart_DeclineCacheSeparatesBases(t *testing.T) {
	const expr = "x/((x+1)*sqrt(1+x^4))"
	f, basis, D, field := qtFixture(t, expr)
	if len(basis.Elements) != 2 {
		t.Fatalf("%s: basis has %d elements, want 2", expr, len(basis.Elements))
	}
	shifted := *basis
	shifted.Elements = []*AlgebraicFunction{basis.Elements[0], basis.Elements[1].Add(basis.Elements[0])}
	if quadraticTorsionDeclineKey(f, &shifted, D, field) == quadraticTorsionDeclineKey(f, basis, D, field) {
		t.Fatal("the bases {1, y} and {1, y+1} share a decline-cache key")
	}
	if cert, _, _ := certifyQuadraticTorsionLogPartRemainder(f, &shifted, D, field); cert != nil {
		t.Fatalf("%s: the out-of-scope basis {1, y+1} produced a certificate", expr)
	}
	if cert, _, why := certifyQuadraticTorsionLogPartRemainder(f, basis, D, field); cert == nil {
		t.Fatalf("%s: after a {1, y+1} decline, the canonical basis declined too: %s", expr, why)
	}
}

// TestQuadraticTorsionLogPart_CoreAttachesTheProof runs the algebraic core end to end: the target
// comes back non-elementary with the typed certificate, which the bridge reports as proved. The
// elementary control comes back without any proof, and the non-torsion row without THIS one (the
// finite-place orbit certificate proves it, Ferratica-xffvm).
func TestQuadraticTorsionLogPart_CoreAttachesTheProof(t *testing.T) {
	run := func(expr string) *IntegrationResult {
		t.Helper()
		f, basis, D, field := qtFixture(t, expr)
		res, err := IntegrateWithField(f, basis, D, field)
		if err != nil {
			t.Fatalf("%s: %v", expr, err)
		}
		if res == nil {
			t.Fatalf("%s: nil result", expr)
		}
		return res
	}
	res := run("x/((x+1)*sqrt(1+x^4))")
	if res.IsElementary || res.Certificate == nil || res.Certificate.QuadraticTorsionLogPart == nil {
		t.Fatalf("target: want a non-elementary result with the torsion certificate, got %+v", res.Certificate)
	}
	if !res.Certificate.provesNonElementary() ||
		certifiedNonElementarySemantics(res) != polynomial.IntegrationSemanticProvedNonElementary {
		t.Fatalf("target: the certificate does not cross the bridge as a proof")
	}
	if !strings.HasPrefix(certifiedNonElementaryReason(res), "certified_non_elementary_quadratic_torsion_log_part") {
		t.Fatalf("target: reason %q", certifiedNonElementaryReason(res))
	}
	if r := run("(x-1)/((x+1)*sqrt(1+x^4))"); !r.IsElementary && r.Certificate != nil && r.Certificate.provesNonElementary() {
		t.Fatalf("elementary control: the core claimed a proof: %s", r.Certificate.Reason)
	}
	if r := run("x/((x+2)*sqrt(1+x^4))"); r.Certificate != nil && r.Certificate.QuadraticTorsionLogPart != nil {
		t.Fatalf("non-torsion row: the torsion route claimed it: %s", r.Certificate.Reason)
	}
}

// TestQuadraticTorsionLogPart_RequiresThePlainDerivation: with x a monomial (D(x) = x, as for
// x = exp(t)), h·dx is not the differential the divisor argument and the certificates are about, so
// the route must decline rather than certify the same coefficients.
func TestQuadraticTorsionLogPart_RequiresThePlainDerivation(t *testing.T) {
	f, basis, D, field := qtFixture(t, "x/((x+1)*sqrt(1+x^4))")
	monomial := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{}, ConstantVars: D.ConstantVars}
	for name, rf := range D.VarDeriv {
		monomial.VarDeriv[name] = rf
	}
	monomial.VarDeriv["x"] = polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	cert, _, why := certifyQuadraticTorsionLogPartRemainder(f, basis, monomial, field)
	if cert != nil {
		t.Fatalf("certified under D(x) = x: %s", cert.Description)
	}
	if !strings.Contains(why, "plain d/dx") {
		t.Fatalf("decline reason %q, want the derivation scope decline", why)
	}
}
