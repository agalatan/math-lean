-- codex-2f29
import Lines
namespace Six

def commTests := values.all fun c => testComm c false && testComm c true

theorem comm_tests : commTests = true := by native_decide
theorem comm_mem {c : Code} (h : c ∈ values) (b : Bool) : testComm c b = true := by
  have p := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp comm_tests c h)
  cases b
  · exact p.1
  · exact p.2
#print axioms comm_mem
end Six
