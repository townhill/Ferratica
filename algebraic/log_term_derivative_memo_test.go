package algebraic

import (
	"math/big"
	"testing"

	"ferratica/parser"
	"ferratica/polynomial"
)

// dlogMemoFixture builds the curve y^2 = 1 + x^3 over Q and returns a constructor for elements of
// its function field from source text.
func dlogMemoFixture(t *testing.T) (*IntegralBasis, *polynomial.DiffOperator, *polynomial.DifferentialField, func(*AlgebraicExtension, string) *AlgebraicFunction) {
	t.Helper()
	builder := polynomial.NewFieldBuilder("x")
	build := func(src string) (*polynomial.PolyOverField, *polynomial.PolyOverField) {
		parsed, errs := parser.Parse(src)
		if len(errs) > 0 {
			t.Fatalf("parse %q: %v", src, errs[0])
		}
		num, den, err := builder.BuildFraction(parsed)
		if err != nil {
			t.Fatalf("field build %q: %v", src, err)
		}
		return num, den
	}
	build("sqrt(1+x^3)")
	field := builder.Field
	top := field.GetTopExtension()
	if top == nil || top.MinimalPoly == nil {
		t.Fatal("expected an algebraic extension")
	}
	ext := NewAlgebraicExtension(top.MinimalPoly, "x", top.Var)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("integral basis: %v", err)
	}
	elem := func(e *AlgebraicExtension, src string) *AlgebraicFunction {
		num, den := build(src)
		f, err := rationalToAlgebraicFunction(num, den, e)
		if err != nil {
			t.Fatalf("convert %q: %v", src, err)
		}
		return f
	}
	return basis, field.DerivOp, field, elem
}

func dlogMemoCounts() (hits, misses int64) {
	return logTermDerivativeMemo.hits.Load(), logTermDerivativeMemo.misses.Load()
}

// TestLogPartRemainderSharesLogTermDerivative pins Ferratica-gmasx: the completion attempts
// of one core call form h - sum dlog(terms) on the same terms, and the derivative of a term is
// computed once. Reuse must be exact: another term, another extension object and another
// coefficient-field hypothesis each compute their own.
func TestLogPartRemainderSharesLogTermDerivative(t *testing.T) {
	basis, D, field, elem := dlogMemoFixture(t)
	ext := basis.Extension
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	h := elem(ext, "x/sqrt(1+x^3)")
	termA := LogTerm{Coeff: one, Argument: elem(ext, "x+sqrt(1+x^3)")}
	termB := LogTerm{Coeff: one, Argument: elem(ext, "x+1+sqrt(1+x^3)")}
	termAScaled := LogTerm{Coeff: polynomial.NewRationalConst(big.NewRat(2, 1)), Argument: termA.Argument}

	direct := func(term LogTerm, b *IntegralBasis, fields ...*polynomial.DifferentialField) *AlgebraicFunction {
		t.Helper()
		d, ok, err := logTermDerivative(term, b, D, fields...)
		if err != nil || !ok || d == nil {
			t.Fatalf("logTermDerivative: ok=%v err=%v", ok, err)
		}
		return h.Add(d.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	}
	remainder := func(terms []LogTerm, b *IntegralBasis, fields ...*polynomial.DifferentialField) *AlgebraicFunction {
		t.Helper()
		r, ok := logPartRemainderAfterTerms(h, terms, b, D, fields...)
		if !ok || r == nil {
			t.Fatal("logPartRemainderAfterTerms declined")
		}
		return r
	}
	same := func(a, b *AlgebraicFunction) bool {
		return hIsZeroAlgebraic(a.Add(b.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1)))))
	}
	delta := func(f func()) (int64, int64) {
		h0, m0 := dlogMemoCounts()
		f()
		h1, m1 := dlogMemoCounts()
		return h1 - h0, m1 - m0
	}

	var first, second *AlgebraicFunction
	if hits, misses := delta(func() { first = remainder([]LogTerm{termA}, basis, field) }); hits != 0 || misses != 1 {
		t.Fatalf("first call: hits=%d misses=%d, want 0 and 1", hits, misses)
	}
	if hits, misses := delta(func() { second = remainder([]LogTerm{termA}, basis, field) }); hits != 1 || misses != 0 {
		t.Fatalf("repeat call: hits=%d misses=%d, want 1 and 0", hits, misses)
	}
	want := direct(termA, basis, field)
	if !same(first, want) || !same(second, want) {
		t.Fatalf("memoized remainder differs from the direct one:\n first=%v\nsecond=%v\n  want=%v", first.Rep, second.Rep, want.Rep)
	}
	if hIsZeroAlgebraic(first) {
		t.Fatal("fixture is degenerate: the remainder is zero")
	}

	variations := []struct {
		name  string
		term  LogTerm
		basis *IntegralBasis
		field []*polynomial.DifferentialField
	}{
		{"another argument", termB, basis, []*polynomial.DifferentialField{field}},
		{"another coefficient", termAScaled, basis, []*polynomial.DifferentialField{field}},
		{"no coefficient field", termA, basis, nil},
	}
	// The same curve as a second extension object: values are bound to their extension, so nothing
	// is shared across the two.
	ext2 := NewAlgebraicExtension(ext.MinimalPoly, ext.BaseVar, ext.ExtVar)
	basis2, err := ComputeIntegralBasis(ext2)
	if err != nil {
		t.Fatalf("integral basis: %v", err)
	}
	variations = append(variations, struct {
		name  string
		term  LogTerm
		basis *IntegralBasis
		field []*polynomial.DifferentialField
	}{"another extension object", LogTerm{Coeff: one, Argument: elem(ext2, "x+sqrt(1+x^3)")}, basis2, []*polynomial.DifferentialField{field}})

	for _, v := range variations {
		t.Run(v.name, func(t *testing.T) {
			var got *AlgebraicFunction
			if v.basis == basis {
				hits, misses := delta(func() { got = remainder([]LogTerm{v.term}, v.basis, v.field...) })
				if hits != 0 || misses != 1 {
					t.Fatalf("hits=%d misses=%d, want a miss", hits, misses)
				}
				if !same(got, direct(v.term, v.basis, v.field...)) {
					t.Fatalf("remainder differs from the direct one: %v", got.Rep)
				}
				if hits, misses := delta(func() { remainder([]LogTerm{v.term}, v.basis, v.field...) }); hits != 1 || misses != 0 {
					t.Fatalf("repeat: hits=%d misses=%d, want a hit", hits, misses)
				}
				return
			}
			h2 := NewAlgebraicFunction(h.Rep, v.basis.Extension)
			h0, m0 := dlogMemoCounts()
			r, ok := logPartRemainderAfterTerms(h2, []LogTerm{v.term}, v.basis, D, v.field...)
			h1, m1 := dlogMemoCounts()
			if !ok || r == nil {
				t.Fatal("declined")
			}
			if h1-h0 != 0 || m1-m0 != 1 {
				t.Fatalf("hits=%d misses=%d, want a miss", h1-h0, m1-m0)
			}
			if r.Extension != v.basis.Extension {
				t.Fatal("remainder is bound to the wrong extension")
			}
		})
	}
}
