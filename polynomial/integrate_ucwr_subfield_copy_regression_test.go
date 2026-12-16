package polynomial

import "testing"

func TestCloneFieldWithoutTopExtension_DefensiveCopy(t *testing.T) {
	field := NewDifferentialField("x")
	ext1 := &Extension{Var: "t1", Type: ExtensionLog, Deriv: rationalOne}
	ext2 := &Extension{Var: "t2", Type: ExtensionExp, Deriv: rationalOne}
	field.Extensions = []*Extension{ext1, ext2}
	field.DerivOp.VarDeriv[ext1.Var] = ext1.Deriv
	field.DerivOp.VarDeriv[ext2.Var] = ext2.Deriv

	sub := cloneFieldWithoutTopExtension(field)
	if sub == nil {
		t.Fatalf("expected non-nil subfield")
	}
	if len(sub.Extensions) != 1 {
		t.Fatalf("expected one extension after dropping top, got %d", len(sub.Extensions))
	}
	if len(field.Extensions) != 2 {
		t.Fatalf("parent extensions changed unexpectedly before mutation")
	}

	// Mutating subfield extension slice must not affect parent.
	sub.Extensions = append(sub.Extensions, &Extension{Var: "u", Type: ExtensionPrimitive, Deriv: rationalOne})
	if len(field.Extensions) != 2 {
		t.Fatalf("parent extensions were modified via shared slice")
	}

	// Mutating subfield derivation map must not affect parent.
	sub.DerivOp.VarDeriv["x"] = NewRationalFuncFromInt(2)
	if got := field.DerivOp.VarDeriv["x"]; got == nil || got.String() != "1" {
		t.Fatalf("parent derivation map was modified via aliasing; got D(x)=%v", got)
	}

	sub.DerivOp.VarDeriv["newVar"] = rationalZero
	if _, exists := field.DerivOp.VarDeriv["newVar"]; exists {
		t.Fatalf("parent derivation map unexpectedly contains subfield-only key")
	}

	if _, exists := sub.DerivOp.VarDeriv["t2"]; exists {
		t.Fatalf("top extension derivative should be removed from subfield map")
	}
}
