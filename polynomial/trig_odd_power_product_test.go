package polynomial

import (
	"ferratica/parser"
	"testing"
)

func TestIntegrateString_TrigOddPowerProduct(t *testing.T) {
	t.Run("SinOddProductCanonical", func(t *testing.T) {
		res, err := IntegrateString("sin(x)^5 * cos(x)^7", "x")
		if err != nil {
			t.Fatalf("IntegrateString error: %v", err)
		}
		want := "(-1/8)*cos(x)^8 + (1/5)*cos(x)^10 - (1/12)*cos(x)^12"
		if res != want {
			t.Fatalf("IntegrateString returned %q, want %q", res, want)
		}
		ver := VerifyByDifferentiation("sin(x)^5 * cos(x)^7", res, "x")
		if ver == nil || !ver.Valid {
			t.Fatalf("verification failed: %+v", ver)
		}
	})

	cases := []string{
		"sin(x)^8 * cos(x)^5",
		"3*sin(2*x+1)^5*cos(2*x+1)^3",
		"2*sin(x)^2*sin(x)^3*cos(x)^7",
	}
	for _, expr := range cases {
		t.Run(expr, func(t *testing.T) {
			res, err := IntegrateString(expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", expr, err)
			}
			if res == "" || IsNoElementaryAnswerOutput(res) {
				t.Fatalf("IntegrateString(%q) = %q, want elementary odd-power trig product", expr, res)
			}
			ver := VerifyByDifferentiation(expr, res, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q with %q: %+v", expr, res, ver)
			}
		})
	}
}

func TestTryIntegrateTrigOddPowerProduct(t *testing.T) {
	parsed, errs := parser.Parse("sin(x)^5 * cos(x)^7")
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse failed: %v", errs)
	}
	got, ok := tryIntegrateTrigOddPowerProduct(parsed, "x")
	want := "(-1/8)*cos(x)^8 + (1/5)*cos(x)^10 - (1/12)*cos(x)^12"
	if !ok {
		t.Fatalf("tryIntegrateTrigOddPowerProduct did not match canonical odd-power product")
	}
	if got != want {
		t.Fatalf("tryIntegrateTrigOddPowerProduct returned %q, want %q", got, want)
	}

	mixedArg, errs := parser.Parse("sin(x)^5 * cos(2*x)^7")
	if len(errs) > 0 || mixedArg == nil {
		t.Fatalf("mixed-arg parse failed: %v", errs)
	}
	if got, ok := tryIntegrateTrigOddPowerProduct(mixedArg, "x"); ok {
		t.Fatalf("tryIntegrateTrigOddPowerProduct incorrectly matched mixed arguments: %q", got)
	}
}

func TestMatchTrigPowerArgRejectsHugeExponentAlias(t *testing.T) {
	parsed, errs := parser.Parse("sin(x)^18446744073709551619")
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("huge-exponent parse failed: %v", errs)
	}
	if name, _, ok := matchTrigPowerArg(parsed, 3); ok {
		t.Fatalf("matchTrigPowerArg accepted huge exponent as power 3 for %s", name)
	}

	cubic, errs := parser.Parse("sin(x)^3")
	if len(errs) > 0 || cubic == nil {
		t.Fatalf("cubic parse failed: %v", errs)
	}
	if name, _, ok := matchTrigPowerArg(cubic, 3); !ok || name != "sin" {
		t.Fatalf("matchTrigPowerArg rejected exact cubic: name=%q ok=%v", name, ok)
	}
}
