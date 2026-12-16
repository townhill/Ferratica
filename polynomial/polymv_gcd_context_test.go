package polynomial

import (
	"fmt"
	"math/big"
	"runtime"
	"sync"
	"testing"
)

func TestPolyMVExactArithmeticIgnoresExhaustedGCDBudget(t *testing.T) {
	x := NewPolyVar("x")
	divisor := x.Add(polyOne)
	wantQuotient := x.Add(NewPolyConst(big.NewRat(2, 1)))
	dividend := divisor.Mul(wantQuotient)

	exhausted := &polyMVGCDContext{work: maxGCDTotalWork}
	if _, ok := polyMVToDenseWithGCDContext(exhausted, dividend); ok {
		t.Fatal("bounded conversion should report an exhausted owning GCD budget")
	}
	if got := polyMVPrimitiveGCDWithContext(exhausted, dividend, divisor); got == nil || !got.IsOne() {
		t.Fatalf("exhausted primitive GCD must decline conservatively with unit gcd, got %v", got)
	}

	// An abandoned/expired GCD must not make ordinary arithmetic reinterpret the
	// nonzero dividend as zero.
	dense := polyMVToDense(dividend)
	if len(dense) == 0 {
		t.Fatalf("exact dense conversion lost nonzero polynomial %s", dividend)
	}

	quotients, remainder, err := PolyMVDivisionWithRemainder(
		dividend,
		[]*PolyMV{divisor},
		MonomialOrder{Kind: MonomialOrderLex, Vars: []string{"x"}},
	)
	if err != nil {
		t.Fatalf("exact division after exhausted GCD context: %v", err)
	}
	if len(quotients) != 1 || !quotients[0].Sub(wantQuotient).IsZero() {
		t.Fatalf("quotient = %v, want %s", quotients, wantQuotient)
	}
	if remainder == nil || !remainder.IsZero() {
		t.Fatalf("remainder = %v, want 0", remainder)
	}
}

func TestPolyMVGCDBudgetChargesDenseCartesianWork(t *testing.T) {
	ctx := &polyMVGCDContext{work: maxGCDTotalWork - 3}
	a := densePoly{
		"x:1": big.NewRat(1, 1),
		"x:2": big.NewRat(1, 1),
	}
	b := densePoly{
		"y:1": big.NewRat(1, 1),
		"y:2": big.NewRat(1, 1),
	}
	if _, ok := densePolyMulWithGCDContext(ctx, a, b); ok {
		t.Fatal("2-by-2 dense product should exceed the three remaining structural work units")
	}
	if !ctx.exhausted() {
		t.Fatal("rejected dense product should mark the request-local budget exhausted")
	}
}

func TestPolyMVGCDConcurrentCallsAreIsolated(t *testing.T) {
	x := NewPolyVar("x")
	cases := []struct {
		name string
		a    *PolyMV
		b    *PolyMV
		want *PolyMV
	}{
		{
			name: "linear_common_factor",
			want: x.Add(polyOne),
		},
		{
			name: "quadratic_common_factor",
			want: x.Mul(x).Add(polyOne),
		},
	}
	for i := range cases {
		cases[i].a = cases[i].want.Mul(x.Add(NewPolyConst(big.NewRat(2, 1))))
		cases[i].b = cases[i].want.Mul(x.Add(NewPolyConst(big.NewRat(3, 1))))
	}

	workers := 4 * runtime.GOMAXPROCS(0)
	if workers < 8 {
		workers = 8
	}
	if workers > 32 {
		workers = 32
	}

	const iterations = 20
	start := make(chan struct{})
	errs := make(chan error, workers)
	var wg sync.WaitGroup
	for worker := 0; worker < workers; worker++ {
		wg.Add(1)
		go func(worker int) {
			defer wg.Done()
			<-start
			for iteration := 0; iteration < iterations; iteration++ {
				tc := cases[(worker+iteration)%len(cases)]
				got := PolyMVGCD(tc.a, tc.b)
				if got != nil && got.Sign() < 0 {
					got = got.Neg()
				}
				if got == nil || !got.Sub(tc.want).IsZero() {
					errs <- fmt.Errorf("worker %d iteration %d %s: gcd=%v, want=%s", worker, iteration, tc.name, got, tc.want)
					return
				}

				quotient, err := PolyMVExactDiv(tc.a, got)
				if err != nil {
					errs <- fmt.Errorf("worker %d iteration %d %s: exact division: %w", worker, iteration, tc.name, err)
					return
				}
				wantQuotient := x.Add(NewPolyConst(big.NewRat(2, 1)))
				if !quotient.Sub(wantQuotient).IsZero() {
					errs <- fmt.Errorf("worker %d iteration %d %s: quotient=%s, want=%s", worker, iteration, tc.name, quotient, wantQuotient)
					return
				}
			}
		}(worker)
	}
	close(start)
	wg.Wait()
	close(errs)
	for err := range errs {
		t.Error(err)
	}
}
