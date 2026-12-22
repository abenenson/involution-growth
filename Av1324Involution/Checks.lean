module

public import Av1324Involution.Defs

/-! # Kernel evaluations at small sizes -/

public section
namespace Av1324Involution

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem avCount_0 : avCount 0 = 1 := by decide +kernel

theorem avCount_1 : avCount 1 = 1 := by decide +kernel

theorem avCount_2 : avCount 2 = 2 := by decide +kernel

theorem avCount_3 : avCount 3 = 6 := by decide +kernel

theorem avCount_4 : avCount 4 = 23 := by decide +kernel

theorem avInvCount_0 : avInvCount 0 = 1 := by decide +kernel

theorem avInvCount_1 : avInvCount 1 = 1 := by decide +kernel

theorem avInvCount_2 : avInvCount 2 = 2 := by decide +kernel

theorem avInvCount_3 : avInvCount 3 = 4 := by decide +kernel

theorem avInvCount_4 : avInvCount 4 = 9 := by decide +kernel

theorem avInvCount_5 : avInvCount 5 = 21 := by decide +kernel

end Av1324Involution
