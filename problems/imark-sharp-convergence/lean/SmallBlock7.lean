import SmallData

namespace IMark.Small

set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem checked505 : allBelow 8 (fun k => allSeeds (k+505)) = true := by decide +kernel
theorem checked513 : allBelow 8 (fun k => allSeeds (k+513)) = true := by decide +kernel
theorem checked521 : allBelow 8 (fun k => allSeeds (k+521)) = true := by decide +kernel
theorem checked529 : allBelow 8 (fun k => allSeeds (k+529)) = true := by decide +kernel
theorem checked537 : allBelow 8 (fun k => allSeeds (k+537)) = true := by decide +kernel
theorem checked545 : allBelow 8 (fun k => allSeeds (k+545)) = true := by decide +kernel
theorem checked553 : allBelow 8 (fun k => allSeeds (k+553)) = true := by decide +kernel
theorem checked561 : allBelow 8 (fun k => allSeeds (k+561)) = true := by decide +kernel
theorem checked569 : allBelow 8 (fun k => allSeeds (k+569)) = true := by decide +kernel

end IMark.Small
