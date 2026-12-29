package polynomial

import (
	"errors"
	"testing"
)

// Ferratica-3jlr: RischDEPoly searched degrees n, 2n+1, ... eight times when a cancellation
// index was not decided (Bronstein pp.198-201) and then reported "no solution". An undecided index
// must surface as ErrRischDEUndecided. (Fixed by Ferratica-0y53q.9; this pins it.)
//
// The solver over algebraic coefficient fields (Ferratica-cwp38) decides these equations when the
// field is known. By hand, "no solution" is right for each: y = A + B*s (+ C*s^2) has no poles, and the
// leading degrees rule out polynomials A, B, C; for b = 1/s over log(x), z = s - x solves Dz + z/s = 0 and
// the rest, the integral of (s+x)*t, needs asinh(x).
func TestRischDEPolyUndecidedIndexIsNotNoSolution(t *testing.T) {
	poly := func(fb *FieldBuilder, src string) *PolyOverField {
		return normalizePolyOverFieldInput(RationalFuncToPolyOverField(rjcsr3RF(t, fb, src), "t"))
	}
	overLog := functionRelationField(t, functionRelationTowers[0])  // s^2 = x^2+1, t = log(x)
	overExp := functionRelationField(t, functionRelationTowers[1])  // s^2 = x^2+1, t = exp(x)
	cubeRoot := functionRelationField(t, functionRelationTowers[2]) // s^3 = x^2+1, t = log(x)
	for _, c := range []struct {
		name string
		fb   *FieldBuilder
		b, c string
	}{
		// RdeBoundDegreePrim (p.198): "is -b = Dz/z with z in k*?" is not decided over Q(x)(s).
		{"primitive, b = 1/s", overLog, "1/s", "t"},
		{"primitive, b = s", overLog, "s", "x*t^2+1"},
		{"primitive over a cube root", cubeRoot, "1/s", "t"},
		// RdeBoundDegreeExp (p.200): "is -b = m*Dt/t + Dz/z?" is not decided over Q(x)(s).
		{"hyperexponential, b = 1/s", overExp, "1/s", "t"},
	} {
		t.Run(c.name, func(t *testing.T) {
			field := c.fb.Field
			res, err := RischDEPolyWithField(poly(c.fb, c.b), poly(c.fb, c.c), field.DerivOp, "t", field)
			if err != nil || res.HasSolution || res.Certificate == nil {
				t.Fatalf("Dy + (%s)y = %s: got %+v, %v; want a proof of no solution", c.b, c.c, res, err)
			}
			withoutAlgebraicCoefficientSolver(t)
			for _, f := range []*DifferentialField{nil, field} {
				res, err := RischDEPolyWithField(poly(c.fb, c.b), poly(c.fb, c.c), field.DerivOp, "t", f)
				if err == nil && !res.HasSolution {
					t.Fatalf("Dy + (%s)y = %s: reported no solution (%v) with an undecided index", c.b, c.c, res.Certificate)
				}
				if err != nil && !errors.Is(err, ErrRischDEUndecided) && !errors.Is(err, errRischDEAlgebraicCoefficientField) {
					t.Fatalf("Dy + (%s)y = %s: %v", c.b, c.c, err)
				}
				if err == nil {
					t.Fatalf("Dy + (%s)y = %s: solved (%v); the test needs an undecided equation", c.b, c.c, res.Y)
				}
			}
		})
	}
}

// withoutAlgebraicCoefficientSolver removes the solver over algebraic coefficient fields for one test.
func withoutAlgebraicCoefficientSolver(t *testing.T) {
	t.Helper()
	previous := getAlgebraicCoefficientSolver()
	RegisterAlgebraicCoefficientSolver(nil)
	t.Cleanup(func() { RegisterAlgebraicCoefficientSolver(previous) })
}
