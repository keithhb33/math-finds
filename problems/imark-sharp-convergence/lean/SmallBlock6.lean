import SmallData

namespace IMark.Small

set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem checked433 : allBelow 8 (fun k => allSeeds (k+433)) = true := by decide +kernel
theorem checked441 : allBelow 8 (fun k => allSeeds (k+441)) = true := by decide +kernel
theorem checked449 : allBelow 8 (fun k => allSeeds (k+449)) = true := by decide +kernel
theorem checked457 : allBelow 8 (fun k => allSeeds (k+457)) = true := by decide +kernel
theorem checked465 : allBelow 8 (fun k => allSeeds (k+465)) = true := by decide +kernel
theorem checked473 : allBelow 8 (fun k => allSeeds (k+473)) = true := by decide +kernel
theorem checked481 : allBelow 8 (fun k => allSeeds (k+481)) = true := by decide +kernel
theorem checked489 : allBelow 8 (fun k => allSeeds (k+489)) = true := by decide +kernel
theorem checked497 : allBelow 8 (fun k => allSeeds (k+497)) = true := by decide +kernel

end IMark.Small
