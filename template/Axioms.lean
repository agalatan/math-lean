import Template

/-! One `#print axioms` line for every theorem that the project claims; the main results are also named in
`axioms/required.txt`. Checked by `scripts/check_axioms.py`. -/

#print axioms Template.commutative_of_exponentTwo
#print axioms Template.inv_eq_self
#print axioms Template.exponentTwo_of_inv_eq_self
#print axioms Template.exponentTwo_iff_inv_eq_self
