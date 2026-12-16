package polynomial

import (
	"sync"
	"testing"
)

func TestRegisterAlgebraicIntegrator_ConcurrentReadWrite(t *testing.T) {
	stub := func(fNum, fDen, minimalPoly *PolyOverField, baseVar, extVar string, D *DiffOperator, field *DifferentialField, tracer Tracer) (*IntegrationResult, error) {
		return &IntegrationResult{}, nil
	}

	prev := getAlgebraicIntegrator()
	t.Cleanup(func() { RegisterAlgebraicIntegrator(prev) })

	var wg sync.WaitGroup
	wg.Add(2)

	go func() {
		defer wg.Done()
		for i := 0; i < 2000; i++ {
			RegisterAlgebraicIntegrator(stub)
			RegisterAlgebraicIntegrator(nil)
		}
	}()

	go func() {
		defer wg.Done()
		for i := 0; i < 4000; i++ {
			_ = getAlgebraicIntegrator()
		}
	}()

	wg.Wait()
}
