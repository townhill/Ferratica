package polynomial

import (
	"os"
	"strings"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
)

// Ferratica-sat8k: public-API rows for the Galois descent over the imaginary unit.

// satRun integrates expr under a wall-clock bound; a hang fails the test instead of blocking it.
func satRun(t *testing.T, expr string, params []string, limit time.Duration) (string, error, time.Duration) {
	t.Helper()
	type res struct {
		s   string
		err error
	}
	done := make(chan res, 1)
	start := time.Now()
	go func() {
		s, err := IntegrateStringWithParams(expr, "x", params)
		done <- res{s, err}
	}()
	select {
	case r := <-done:
		return r.s, r.err, time.Since(start)
	case <-time.After(loadbudget.Scale(limit)):
		t.Fatalf("%q did not finish within the load-scaled bound %v", expr, limit)
		return "", nil, 0
	}
}

func TestImaginaryUnitDescentPublicRows(t *testing.T) {
	// The first row is fast and runs by default; the other two take about 30 s each after the
	// descent (they ran 1010 s and over 60 s before it), so they are gated like the cz847 rows.
	rows := []struct {
		expr       string
		params     []string
		mustHave   string
		elementary bool
		slow       bool
	}{
		{"sqrt(d*x)*(a+i*a*x)/(1+x^2)", []string{"a", "d"}, "", true, false},
		{"sqrt(1-x^4)*(x+i)^2/(x-i)^6", nil, "", false, true},
		{"(e*sec(c+d*x))^(7/2)/(a+i*a*tan(c+d*x))^4", []string{"a", "c", "d", "e"}, "elliptic_e", false, true},
		// RUBI 1.1.1.4 line 67: passing i to integrateQuadraticPolynomial's B-part Risch DE (not
		// only to its A-part) made this run > 360 s instead of ~50 s (Ferratica-hdo74).
		{"(c*i+d*i*x)/(sqrt(c+d*x)*sqrt(e+f*x)*sqrt(g+h*x))", []string{"c", "d", "e", "f", "g", "h"}, "AppellF1", false, true},
	}
	for _, row := range rows {
		row := row
		t.Run(row.expr, func(t *testing.T) {
			if row.slow && os.Getenv("BL_SLOW_TESTS") != "1" {
				t.Skip("set BL_SLOW_TESTS=1: about 30 s")
			}
			got, err, elapsed := satRun(t, row.expr, row.params, 120*time.Second)
			t.Logf("%v answer=%.300s", elapsed.Round(time.Millisecond), got)
			if err != nil {
				t.Fatalf("error: %v", err)
			}
			if row.mustHave != "" && !strings.Contains(got, row.mustHave) {
				t.Fatalf("answer lacks %q: %.300s", row.mustHave, got)
			}
			if row.elementary && (isNonElementaryOutputString(got) || strings.TrimSpace(got) == "") {
				t.Fatalf("want an elementary answer, got %q", got)
			}
		})
	}
}
