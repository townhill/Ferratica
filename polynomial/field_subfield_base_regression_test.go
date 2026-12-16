package polynomial

import "testing"

func TestGetSubField_BaseFieldReturnsNil(t *testing.T) {
	field := NewDifferentialField("x")
	if sub := field.GetSubField(); sub != nil {
		t.Fatalf("expected nil subfield at base level, got non-nil")
	}
}
