package polynomial

import "testing"

func TestDefiniteIntegrateString_CosPowerDifferenceHalfline(t *testing.T) {
	tests := []struct {
		name string
		expr string
		want string
	}{
		{
			name: "p1",
			expr: "(cos(2*x)-cos(5*x))/x",
			want: "log(5/2)",
		},
		{
			name: "p2",
			expr: "(cos(2*x)^2-cos(5*x)^2)/x",
			want: "(1/2)*(log(5/2))",
		},
		{
			name: "p3",
			expr: "(cos(2*x)^3-cos(5*x)^3)/x",
			want: "log(5/2)",
		},
		{
			name: "p4",
			expr: "(cos(2*x)^4-cos(5*x)^4)/x",
			want: "(5/8)*(log(5/2))",
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			got, err := DefiniteIntegrateString(tc.expr, "x", "0", "inf")
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if got != tc.want {
				t.Fatalf("unexpected result: got %q want %q", got, tc.want)
			}
		})
	}
}

func TestDefiniteIntegrateString_CosPowerDifferenceGuards(t *testing.T) {
	if _, err := DefiniteIntegrateString("(cos(2*x)^2-cos(5*x)^3)/x", "x", "0", "inf"); err == nil {
		t.Fatalf("expected mismatched-power rejection")
	}
	if _, err := DefiniteIntegrateString("(cos(2*x)^(1/2)-cos(5*x)^(1/2))/x", "x", "0", "inf"); err == nil {
		t.Fatalf("expected non-integer power rejection")
	}
	if _, err := DefiniteIntegrateString("(cos(-2*x)^3-cos(5*x)^3)/x", "x", "0", "inf"); err == nil {
		t.Fatalf("expected non-positive scale rejection")
	}
}
