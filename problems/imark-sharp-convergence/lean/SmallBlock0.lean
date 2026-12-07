import SmallData

namespace IMark.Small

set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem checked1 : allBelow 8 (fun k => allSeeds (k+1)) = true := by decide +kernel
theorem checked9 : allBelow 8 (fun k => allSeeds (k+9)) = true := by decide +kernel
theorem checked17 : allBelow 8 (fun k => allSeeds (k+17)) = true := by decide +kernel
theorem checked25 : allBelow 8 (fun k => allSeeds (k+25)) = true := by decide +kernel
theorem checked33 : allBelow 8 (fun k => allSeeds (k+33)) = true := by decide +kernel
theorem checked41 : allBelow 8 (fun k => allSeeds (k+41)) = true := by decide +kernel
theorem checked49 : allBelow 8 (fun k => allSeeds (k+49)) = true := by decide +kernel
theorem checked57 : allBelow 8 (fun k => allSeeds (k+57)) = true := by decide +kernel
theorem checked65 : allBelow 8 (fun k => allSeeds (k+65)) = true := by decide +kernel

end IMark.Small
