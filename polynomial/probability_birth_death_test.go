package polynomial

import (
	"strings"
	"testing"
)

func TestSimpleBirthWaitingString(t *testing.T) {
	got, err := SimpleBirthWaitingString("2", "2", "3")
	if err != nil {
		t.Fatalf("SimpleBirthWaitingString error: %v", err)
	}
	for _, want := range []string{
		"interbirth_distributions = [Exponential(4), Exponential(6), Exponential(8)]",
		"mean_waiting_time = 13/24",
		"variance_waiting_time = 61/576",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in\n%s", want, got)
		}
	}
}

func TestSimpleBirthProcessString(t *testing.T) {
	got, err := SimpleBirthProcessString("beta", "1", "t")
	if err != nil {
		t.Fatalf("SimpleBirthProcessString error: %v", err)
	}
	compact := strings.ReplaceAll(got, " ", "")
	for _, want := range []string{
		"distribution=GeometricStart1(exp((-(beta*t))))",
		"mean_population=exp((beta*t))",
		"tail_probability=P(X(t)>x)=((1-exp((-(beta*t)))))^x",
	} {
		if !strings.Contains(compact, want) {
			t.Fatalf("expected %q in\n%s", want, got)
		}
	}
}

func TestPureDeathProcessString(t *testing.T) {
	got, err := PureDeathProcessString("nu", "3", "t")
	if err != nil {
		t.Fatalf("PureDeathProcessString error: %v", err)
	}
	compact := strings.ReplaceAll(got, " ", "")
	for _, want := range []string{
		"distribution=Binomial(3,exp((-(nu*t))))",
		"extinction_cdf=((1-exp((-(nu*t)))))^3",
		"mean_time_to_extinction=(11/6)/nu",
	} {
		if !strings.Contains(compact, want) {
			t.Fatalf("expected %q in\n%s", want, got)
		}
	}
}

func TestSimpleBirthDeathProcessString_UnequalRates(t *testing.T) {
	got, err := SimpleBirthDeathProcessString("3/2", "1", "4", "t")
	if err != nil {
		t.Fatalf("SimpleBirthDeathProcessString unequal error: %v", err)
	}
	compact := strings.ReplaceAll(got, " ", "")
	for _, want := range []string{
		"eventual_extinction_probability=16/81",
		"survival_with_unbounded_growth_probability=65/81",
		"mean_population=(4*exp((1/2*t)))",
	} {
		if !strings.Contains(compact, want) {
			t.Fatalf("expected %q in\n%s", want, got)
		}
	}
}

func TestSimpleBirthDeathProcessString_EqualRates(t *testing.T) {
	got, err := SimpleBirthDeathProcessString("1", "1", "1", "t")
	if err != nil {
		t.Fatalf("SimpleBirthDeathProcessString equal error: %v", err)
	}
	compact := strings.ReplaceAll(got, " ", "")
	for _, want := range []string{
		"eventual_extinction_probability=1",
		"extinction_by_time=(t)/((t+1))",
		"mean_population=1",
	} {
		if !strings.Contains(compact, want) {
			t.Fatalf("expected %q in\n%s", want, got)
		}
	}
}

func TestSimpleBirthDeathEmbeddedString(t *testing.T) {
	got, err := SimpleBirthDeathEmbeddedString("3/2", "1", "4", "10")
	if err != nil {
		t.Fatalf("SimpleBirthDeathEmbeddedString error: %v", err)
	}
	for _, want := range []string{
		"p_birth = 3/5",
		"eventual_extinction_probability = 16/81",
		"probability_hit_threshold_before_0 = 9477/11605",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in\n%s", want, got)
		}
	}
}

func TestImmigrationDeathProcessString(t *testing.T) {
	got, err := ImmigrationDeathProcessString("3", "2", "4", "t")
	if err != nil {
		t.Fatalf("ImmigrationDeathProcessString error: %v", err)
	}
	compact := strings.ReplaceAll(got, " ", "")
	for _, want := range []string{
		"initial_survivors_distribution=Binomial(4,exp((-(2*t))))",
		"immigrant_survivors_distribution=Poisson((3/2*(1-exp((-(2*t))))))",
		"equilibrium_distribution=Poisson(3/2)",
	} {
		if !strings.Contains(compact, want) {
			t.Fatalf("expected %q in\n%s", want, got)
		}
	}
}

func TestBirthDeathForwardString(t *testing.T) {
	got, err := BirthDeathForwardString("beta*x+lambda", "nu*x", "t")
	if err != nil {
		t.Fatalf("BirthDeathForwardString error: %v", err)
	}
	compact := strings.ReplaceAll(got, " ", "")
	for _, want := range []string{
		"beta_x=x*beta+lambda",
		"nu_x=x*nu",
		"forward_equation_x0=dp_0/dt=(nu)*p_1-(lambda)*p_0",
		"forward_equation_general=dp_x/dt=",
	} {
		if !strings.Contains(compact, want) {
			t.Fatalf("expected %q in\n%s", want, got)
		}
	}
}
