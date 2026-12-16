package polynomial

import "testing"

func TestTryEvaluateNumericString_SinHalf50DP(t *testing.T) {
	got, handled, err := TryEvaluateNumericString("sin(.5)", 50)
	if err != nil {
		t.Fatalf("TryEvaluateNumericString returned error: %v", err)
	}
	if !handled {
		t.Fatalf("expected numeric evaluator to handle sin(.5)")
	}
	want := "0.47942553860420300027328793521557138808180336794060"
	if got != want {
		t.Fatalf("unexpected numeric result:\n got: %s\nwant: %s", got, want)
	}
}

func TestTryEvaluateNumericString_SymbolicInputNotHandled(t *testing.T) {
	_, handled, err := TryEvaluateNumericString("sin(x)", 50)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if handled {
		t.Fatalf("did not expect symbolic input to be handled numerically")
	}
}

func TestTryEvaluateNumericString_UnsupportedNumericFunctionErrors(t *testing.T) {
	_, handled, err := TryEvaluateNumericString("log(2)", 30)
	if !handled {
		t.Fatalf("expected numeric expression to be handled")
	}
	if err == nil {
		t.Fatalf("expected unsupported numeric function error")
	}
}

func TestTryEvaluateNumericString_ArctanOne50DP(t *testing.T) {
	got, handled, err := TryEvaluateNumericString("arctan(1)", 50)
	if err != nil {
		t.Fatalf("TryEvaluateNumericString returned error: %v", err)
	}
	if !handled {
		t.Fatalf("expected numeric evaluator to handle arctan(1)")
	}
	want := "0.78539816339744830961566084581987572104929234984378"
	if got != want {
		t.Fatalf("unexpected numeric result:\n got: %s\nwant: %s", got, want)
	}
}

func TestTryEvaluateNumericString_ArcsinHalf50DP(t *testing.T) {
	got, handled, err := TryEvaluateNumericString("arcsin(.5)", 50)
	if err != nil {
		t.Fatalf("TryEvaluateNumericString returned error: %v", err)
	}
	if !handled {
		t.Fatalf("expected numeric evaluator to handle arcsin(.5)")
	}
	want := "0.52359877559829887307710723054658381403286156656252"
	if got != want {
		t.Fatalf("unexpected numeric result:\n got: %s\nwant: %s", got, want)
	}
}

func TestTryEvaluateNumericString_ArccosHalf50DP(t *testing.T) {
	got, handled, err := TryEvaluateNumericString("arccos(.5)", 50)
	if err != nil {
		t.Fatalf("TryEvaluateNumericString returned error: %v", err)
	}
	if !handled {
		t.Fatalf("expected numeric evaluator to handle arccos(.5)")
	}
	want := "1.04719755119659774615421446109316762806572313312504"
	if got != want {
		t.Fatalf("unexpected numeric result:\n got: %s\nwant: %s", got, want)
	}
}

func TestTryEvaluateNumericString_InverseTrigAliases50DP(t *testing.T) {
	atanAlias, handled, err := TryEvaluateNumericString("atan(1)", 50)
	if err != nil {
		t.Fatalf("atan alias error: %v", err)
	}
	if !handled {
		t.Fatalf("atan alias should be handled")
	}
	atanCanonical, handled, err := TryEvaluateNumericString("arctan(1)", 50)
	if err != nil {
		t.Fatalf("arctan canonical error: %v", err)
	}
	if !handled {
		t.Fatalf("arctan canonical should be handled")
	}
	if atanAlias != atanCanonical {
		t.Fatalf("atan alias mismatch: %s vs %s", atanAlias, atanCanonical)
	}

	asinAlias, handled, err := TryEvaluateNumericString("asin(.5)", 50)
	if err != nil {
		t.Fatalf("asin alias error: %v", err)
	}
	if !handled {
		t.Fatalf("asin alias should be handled")
	}
	asinCanonical, handled, err := TryEvaluateNumericString("arcsin(.5)", 50)
	if err != nil {
		t.Fatalf("arcsin canonical error: %v", err)
	}
	if !handled {
		t.Fatalf("arcsin canonical should be handled")
	}
	if asinAlias != asinCanonical {
		t.Fatalf("asin alias mismatch: %s vs %s", asinAlias, asinCanonical)
	}

	acosAlias, handled, err := TryEvaluateNumericString("acos(.5)", 50)
	if err != nil {
		t.Fatalf("acos alias error: %v", err)
	}
	if !handled {
		t.Fatalf("acos alias should be handled")
	}
	acosCanonical, handled, err := TryEvaluateNumericString("arccos(.5)", 50)
	if err != nil {
		t.Fatalf("arccos canonical error: %v", err)
	}
	if !handled {
		t.Fatalf("arccos canonical should be handled")
	}
	if acosAlias != acosCanonical {
		t.Fatalf("acos alias mismatch: %s vs %s", acosAlias, acosCanonical)
	}
}

func TestTryEvaluateNumericString_InverseTrigDomainErrors(t *testing.T) {
	_, handled, err := TryEvaluateNumericString("arcsin(2)", 20)
	if !handled {
		t.Fatalf("expected arcsin(2) to be treated as numeric")
	}
	if err == nil {
		t.Fatalf("expected domain error for arcsin(2)")
	}

	_, handled, err = TryEvaluateNumericString("arccos(-2)", 20)
	if !handled {
		t.Fatalf("expected arccos(-2) to be treated as numeric")
	}
	if err == nil {
		t.Fatalf("expected domain error for arccos(-2)")
	}
}

func TestTryEvaluateNumericString_Bernoulli10(t *testing.T) {
	got, handled, err := TryEvaluateNumericString("bernoulli(10)", 20)
	if err != nil {
		t.Fatalf("TryEvaluateNumericString returned error: %v", err)
	}
	if !handled {
		t.Fatalf("expected numeric evaluator to handle bernoulli(10)")
	}
	want := "0.07575757575757575758"
	if got != want {
		t.Fatalf("unexpected numeric result:\n got: %s\nwant: %s", got, want)
	}
}
