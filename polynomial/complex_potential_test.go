package polynomial

import (
	"strings"
	"testing"
)

func TestComplexPotentialModelFlows(t *testing.T) {
	got, err := UniformFlowString("U", "0", "z")
	if err != nil {
		t.Fatalf("UniformFlowString returned error: %v", err)
	}
	assertComplexTextEqual(t, got, "U*z")

	got, err = SourceFlowString("k", "0", "z")
	if err != nil {
		t.Fatalf("SourceFlowString returned error: %v", err)
	}
	for _, want := range []string{"k", "log(z)", "pi"} {
		if !strings.Contains(got, want) {
			t.Fatalf("SourceFlowString output %q missing %q", got, want)
		}
	}

	got, err = VortexFlowString("k", "0", "z")
	if err != nil {
		t.Fatalf("VortexFlowString returned error: %v", err)
	}
	for _, want := range []string{"i", "log(z)", "pi"} {
		if !strings.Contains(got, want) {
			t.Fatalf("VortexFlowString output %q missing %q", got, want)
		}
	}

	got, err = DoubletFlowString("k", "0", "z")
	if err != nil {
		t.Fatalf("DoubletFlowString returned error: %v", err)
	}
	assertComplexTextEqual(t, got, "k/z")
}

func TestComplexPotentialDecomposition(t *testing.T) {
	got, err := VelocityPotentialString("source_flow(k,0,z)", "z")
	if err != nil {
		t.Fatalf("VelocityPotentialString returned error: %v", err)
	}
	for _, want := range []string{"log(abs(z))", "k", "pi"} {
		if !strings.Contains(got, want) {
			t.Fatalf("VelocityPotentialString output %q missing %q", got, want)
		}
	}

	got, err = StreamFunctionString("source_flow(k,0,z)", "z")
	if err != nil {
		t.Fatalf("StreamFunctionString(source) returned error: %v", err)
	}
	for _, want := range []string{"arg(z)", "k", "pi"} {
		if !strings.Contains(got, want) {
			t.Fatalf("StreamFunctionString(source) output %q missing %q", got, want)
		}
	}

	got, err = StreamFunctionString("vortex_flow(k,0,z)", "z")
	if err != nil {
		t.Fatalf("StreamFunctionString(vortex) returned error: %v", err)
	}
	for _, want := range []string{"log(abs(z))", "k", "pi"} {
		if !strings.Contains(got, want) {
			t.Fatalf("StreamFunctionString(vortex) output %q missing %q", got, want)
		}
	}
}

func TestComplexPotentialMappingAndDerivedVelocity(t *testing.T) {
	got, err := FlowMapString("uniform_flow(U,0,z)", "joukowski(z)", "z")
	if err != nil {
		t.Fatalf("FlowMapString returned error: %v", err)
	}
	for _, want := range []string{"U", "z", "/z"} {
		if !strings.Contains(got, want) {
			t.Fatalf("FlowMapString output %q missing %q", got, want)
		}
	}

	got, err = VelocityFromPotentialString("source_flow(k,0,z)", "z")
	if err != nil {
		t.Fatalf("VelocityFromPotentialString returned error: %v", err)
	}
	for _, want := range []string{"k", "z", "pi"} {
		if !strings.Contains(got, want) {
			t.Fatalf("VelocityFromPotentialString output %q missing %q", got, want)
		}
	}

	got, err = CylinderFlowString("a", "U", "0", "z")
	if err != nil {
		t.Fatalf("CylinderFlowString returned error: %v", err)
	}
	for _, want := range []string{"U", "z", "a^2", "/z"} {
		if !strings.Contains(got, want) {
			t.Fatalf("CylinderFlowString output %q missing %q", got, want)
		}
	}
}

func TestJoukowskiCommands(t *testing.T) {
	got, err := JoukowskiString("z")
	if err != nil {
		t.Fatalf("JoukowskiString returned error: %v", err)
	}
	assertComplexTextEqual(t, got, "z + 1/z")

	got, err = JoukowskiInverseString("w")
	if err != nil {
		t.Fatalf("JoukowskiInverseString returned error: %v", err)
	}
	for _, want := range []string{"sqrt(", "w", "/2"} {
		if !strings.Contains(got, want) {
			t.Fatalf("JoukowskiInverseString output %q missing %q", got, want)
		}
	}
}
