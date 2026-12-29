package polynomial

// Regression for Ferratica-xakp: bare log-of-trig integrands (log(tan x),
// log(1±cos x)) ground for the trig-carrier route's full budget (>30s, the reported
// "broad polynomial test hang") before declining. Two fixes: an early log-trig identity
// rewrite (log(tan)=log(sin)-log(cos), log(1±cos)=log(2)+2log(cos/sin(x/2))) routes them
// to the working Clausen handler, and a bare-log guard makes the odd-cofactor trig-carrier
// route skip integrands that are a whole log(...) call (no odd cofactor to substitute),
// which the 6hw7 product family cos(x)*log(sin x)*sin^n does not trigger.

import (
	"strings"
	"testing"
	"time"
)

func TestLogTrigIdentityNoHang(t *testing.T) {
	cases := []struct {
		expr        string
		wantPolylog bool // true: must return a polylog form; false: a quick clean decline is acceptable
	}{
		// The exponential-polylogarithm route answers all three, certified. They were Clausen primitives
		// until Ferratica-lowhx: right for log(1±cos(x)), whose argument is never negative, but
		// only labelled pending review, and wrong for log(tan(x)) wherever tan(x) < 0.
		{"log(tan(x))", true},
		{"log(1+cos(x))", true},
		{"log(1-cos(x))", true},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			done := make(chan string, 1)
			go func() {
				r, err := IntegrateString(tc.expr, "x")
				if err != nil {
					r = "ERR:" + err.Error()
				}
				done <- r
			}()
			select {
			case got := <-done:
				if tc.wantPolylog {
					if !strings.Contains(got, "polylog") {
						t.Fatalf("expected a polylog primitive for %q, got %q", tc.expr, got)
					}
				} else if strings.HasPrefix(got, "ERR:") {
					t.Fatalf("unexpected error for %q: %s", tc.expr, got)
				}
			case <-time.After(parallelLoadTimeout(30 * time.Second)):
				t.Fatalf("IntegrateString(%q) did not complete (trig-carrier hang regression)", tc.expr)
			}
		})
	}

	// The 6hw7 product family must remain handled by the trig-carrier route (the bare-log
	// guard only skips a WHOLE log(...) integrand, not a log cofactor in a product).
	t.Run("6hw7_product_unaffected", func(t *testing.T) {
		done := make(chan string, 1)
		go func() {
			r, _ := IntegrateString("cos(x)*log(sin(x))*sin(x)^2", "x")
			done <- r
		}()
		select {
		case got := <-done:
			if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("6hw7 product regressed to non-elementary: %q", got)
			}
		case <-time.After(parallelLoadTimeout(60 * time.Second)):
			t.Fatalf("6hw7 product timed out")
		}
	})
}
