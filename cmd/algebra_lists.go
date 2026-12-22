package cmd

import (
	"fmt"
	"strconv"
	"strings"

	"ferratica/polynomial"
)

// overListEntries applies an operation on one expression to each entry of a list literal, and to the
// entries of the lists in it, so a matrix is mapped entry by entry. The result is in the input
// syntax, [r1, r2]. An expression that is not a list goes to op as it was given. The first entry
// that op declines declines the whole list, since a list with a hole would not be a result; the
// reason names the entry by its position, "entry 2,1" for row 2, column 1.
func overListEntries(expr string, op func(entry string) (string, error)) (string, error) {
	return overListEntriesAt(expr, nil, op)
}

func overListEntriesAt(expr string, at []string, op func(entry string) (string, error)) (string, error) {
	entries, isList := polynomial.ListEntriesString(expr)
	if !isList {
		result, err := op(expr)
		if err != nil && len(at) > 0 {
			return "", fmt.Errorf("entry %s of the list: %w", strings.Join(at, ","), err)
		}
		return result, err
	}
	results := make([]string, len(entries))
	for i, entry := range entries {
		position := append(append([]string{}, at...), strconv.Itoa(i+1))
		result, err := overListEntriesAt(entry, position, op)
		if err != nil {
			return "", err
		}
		results[i] = result
	}
	return "[" + strings.Join(results, ", ") + "]", nil
}
