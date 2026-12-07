import SmallData

namespace IMark.Small

set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem checked73 : allBelow 8 (fun k => allSeeds (k+73)) = true := by decide +kernel
theorem checked81 : allBelow 8 (fun k => allSeeds (k+81)) = true := by decide +kernel
theorem checked89 : allBelow 8 (fun k => allSeeds (k+89)) = true := by decide +kernel
theorem checked97 : allBelow 8 (fun k => allSeeds (k+97)) = true := by decide +kernel
theorem checked105 : allBelow 8 (fun k => allSeeds (k+105)) = true := by decide +kernel
theorem checked113 : allBelow 8 (fun k => allSeeds (k+113)) = true := by decide +kernel
theorem checked121 : allBelow 8 (fun k => allSeeds (k+121)) = true := by decide +kernel
theorem checked129 : allBelow 8 (fun k => allSeeds (k+129)) = true := by decide +kernel
theorem checked137 : allBelow 8 (fun k => allSeeds (k+137)) = true := by decide +kernel

end IMark.Small
