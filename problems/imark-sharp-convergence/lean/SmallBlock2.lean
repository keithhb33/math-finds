import SmallData

namespace IMark.Small

set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem checked145 : allBelow 8 (fun k => allSeeds (k+145)) = true := by decide +kernel
theorem checked153 : allBelow 8 (fun k => allSeeds (k+153)) = true := by decide +kernel
theorem checked161 : allBelow 8 (fun k => allSeeds (k+161)) = true := by decide +kernel
theorem checked169 : allBelow 8 (fun k => allSeeds (k+169)) = true := by decide +kernel
theorem checked177 : allBelow 8 (fun k => allSeeds (k+177)) = true := by decide +kernel
theorem checked185 : allBelow 8 (fun k => allSeeds (k+185)) = true := by decide +kernel
theorem checked193 : allBelow 8 (fun k => allSeeds (k+193)) = true := by decide +kernel
theorem checked201 : allBelow 8 (fun k => allSeeds (k+201)) = true := by decide +kernel
theorem checked209 : allBelow 8 (fun k => allSeeds (k+209)) = true := by decide +kernel

end IMark.Small
