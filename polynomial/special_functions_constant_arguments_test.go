package polynomial

import "testing"

func TestSpecialFunctionConstantArguments_NoExtensionsCreated(t *testing.T) {
	builder := NewFieldBuilder("x")
	got := buildSpecialExpr(t, builder, "erf(0)+erfc(0)+FresnelS(0)+FresnelC(0)").Simplify()
	want := NewRationalOne() // erf(0)=0, erfc(0)=1, FresnelS(0)=0, FresnelC(0)=0

	if !IsZeroInField(got.Sub(want), builder.Field) {
		t.Fatalf("expected simplified constant 1, got %v", got)
	}
	if len(builder.Field.Extensions) != 0 {
		t.Fatalf("expected no primitive extensions for known constant special values, got %d", len(builder.Field.Extensions))
	}
}

func TestIntegrateString_SpecialFunctionConstantArguments(t *testing.T) {
	testCases := []struct {
		expr string
		want string
	}{
		{expr: "erf(0)", want: "0"},
		{expr: "erfc(0)", want: "x"},
		{expr: "FresnelS(0)", want: "0"},
		{expr: "FresnelC(0)", want: "0"},
	}

	for _, tc := range testCases {
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			if got != tc.want {
				t.Fatalf("IntegrateString(%q) = %q, want %q", tc.expr, got, tc.want)
			}
		})
	}
}
