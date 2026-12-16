package polynomial

import (
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
	"time"
)

func runParametricSolveWithTimeout(
	t *testing.T,
	a, b, g *PolyOverField,
	cList []*PolyOverField,
	D *DiffOperator,
	fieldVar string,
	n int,
	field *DifferentialField,
) {
	t.Helper()

	done := make(chan struct{})
	panicCh := make(chan any, 1)

	go func() {
		defer func() {
			if r := recover(); r != nil {
				panicCh <- r
			}
			close(done)
		}()
		_, _, _, _ = RischDEParametric(a, b, g, cList, D, fieldVar, n, field)
	}()

	select {
	case <-done:
	case p := <-panicCh:
		t.Fatalf("parametric solve panicked: %v", p)
	case <-time.After(parallelLoadTimeout(2 * time.Second)):
		t.Fatalf("parametric solve timed out (possible redispatch recursion)")
	}
}

func TestRischDEParametricTan_DoesNotRedispatchToTopLevel(t *testing.T) {
	_, thisFile, _, ok := runtime.Caller(0)
	if !ok {
		t.Fatal("runtime.Caller failed")
	}
	dir := filepath.Dir(thisFile)
	srcPath := filepath.Join(dir, "risch_de_tan_parametric.go")
	data, err := os.ReadFile(srcPath)
	if err != nil {
		t.Fatalf("failed reading %s: %v", srcPath, err)
	}
	src := string(data)

	start := strings.Index(src, "func RischDEParametricTan")
	if start < 0 {
		t.Fatalf("RischDEParametricTan not found in %s", srcPath)
	}
	block := src[start:]

	if strings.Contains(block, "return RischDEParametric(") {
		t.Fatalf("RischDEParametricTan should not redispatch to RischDEParametric directly")
	}
}

func TestRischDEParametricTan_NoLoopWhenGcdWithSpecialIsOne(t *testing.T) {
	fieldVar := "t"
	field := makeTestField(fieldVar, makeNonlinearDt(fieldVar))

	a := NewPolyOverFieldConst(rationalOne)
	b := NewPolyOverFieldVar(fieldVar) // gcd(t, t^2+1) = 1
	g := NewPolyOverFieldConst(rationalOne)
	cList := []*PolyOverField{NewPolyOverFieldConst(rationalOne)}

	runParametricSolveWithTimeout(t, a, b, g, cList, field.DerivOp, fieldVar, 2, field)
}

func TestRischDEParametricTan_NoLoopWhenGNotDivisibleBySpecialFactor(t *testing.T) {
	fieldVar := "t"
	field := makeTestField(fieldVar, makeNonlinearDt(fieldVar))

	a := NewPolyOverFieldConst(rationalOne)
	b := createTSquaredPlusOne(fieldVar) // gcd(b, t^2+1) has degree 2
	g := NewPolyOverFieldVar(fieldVar)   // not divisible by t^2+1

	runParametricSolveWithTimeout(t, a, b, g, nil, field.DerivOp, fieldVar, 3, field)
}

func TestRischDEParametricTan_NoLoopWhenParametricTermNotDivisibleBySpecialFactor(t *testing.T) {
	fieldVar := "t"
	field := makeTestField(fieldVar, makeNonlinearDt(fieldVar))

	a := NewPolyOverFieldConst(rationalOne)
	b := createTSquaredPlusOne(fieldVar) // gcd(b, t^2+1) has degree 2
	g := NewPolyOverFieldZero()
	cList := []*PolyOverField{
		NewPolyOverFieldVar(fieldVar), // not divisible by t^2+1
	}

	runParametricSolveWithTimeout(t, a, b, g, cList, field.DerivOp, fieldVar, 3, field)
}
