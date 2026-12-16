package polynomial

import "testing"

func TestDefiniteIntegrateString_Chapter2LogTrigTemplates(t *testing.T) {
	ClearAssumptions()
	defer ClearAssumptions()
	if _, err := AssumeString("alpha", "unit_interval"); err != nil {
		t.Fatalf("failed to set alpha assumption: %v", err)
	}

	tests := []struct {
		name     string
		expr     string
		variable string
		upper    string
		want     string
	}{
		{
			name:     "eq_2_18",
			expr:     "log(1+alpha*sin(theta)^2)",
			variable: "theta",
			upper:    "pi/2",
			want:     "pi*log((1+sqrt(1+(alpha)))/2)",
		},
		{
			name:     "eq_2_19",
			expr:     "log(1+alpha*cos(theta))/cos(theta)",
			variable: "theta",
			upper:    "pi",
			want:     "pi*arcsin(alpha)",
		},
		{
			name:     "eq_2_21",
			expr:     "log(1+alpha*cos(theta))",
			variable: "theta",
			upper:    "pi",
			want:     "pi*log((1+sqrt(1-(alpha)^2))/2)",
		},
		{
			name:     "eq_2_22_inside_unit_interval",
			expr:     "log(1-2*(1/2)*cos(x)+(1/2)^2)",
			variable: "x",
			upper:    "pi",
			want:     "0",
		},
		{
			name:     "eq_2_22_outside_unit_interval",
			expr:     "log(1-2*(2)*cos(x)+(2)^2)",
			variable: "x",
			upper:    "pi",
			want:     "pi*log((2)^2)",
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			got, err := DefiniteIntegrateString(tc.expr, tc.variable, "0", tc.upper)
			if err != nil {
				t.Fatalf("unexpected error: %v", err)
			}
			if got != tc.want {
				t.Fatalf("unexpected result: got %q want %q", got, tc.want)
			}
		})
	}
}

func TestDefiniteIntegrateString_Chapter2LogTrigGuards(t *testing.T) {
	ClearAssumptions()
	defer ClearAssumptions()
	if _, err := DefiniteIntegrateString("log(1-2*sin(theta)^2)", "theta", "0", "pi/2"); err == nil {
		t.Fatalf("expected alpha>=-1 guard rejection for 2.18")
	}
	if _, err := DefiniteIntegrateString("log(1+2*cos(theta))/cos(theta)", "theta", "0", "pi"); err == nil {
		t.Fatalf("expected |alpha|<=1 guard rejection for 2.19")
	}
	if _, err := DefiniteIntegrateString("log(1+2*cos(theta))", "theta", "0", "pi"); err == nil {
		t.Fatalf("expected |alpha|<=1 guard rejection for 2.21")
	}
	if _, err := DefiniteIntegrateString("log(1-2*alpha*cos(x)+alpha^2)", "x", "0", "pi"); err == nil {
		t.Fatalf("expected numeric-alpha-only guard for 2.22")
	}
	if _, err := DefiniteIntegrateString("log(1+alpha*sin(theta)^2)", "theta", "0", "pi/2"); err == nil {
		t.Fatalf("expected symbolic alpha rejection for 2.18 without assumptions")
	}
	if _, err := DefiniteIntegrateString("log(1+alpha*cos(theta))", "theta", "0", "pi"); err == nil {
		t.Fatalf("expected symbolic alpha rejection for 2.21 without assumptions")
	}
}
