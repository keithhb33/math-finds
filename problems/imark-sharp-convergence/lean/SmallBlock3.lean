import SmallData

namespace IMark.Small

set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem checked217 : allBelow 8 (fun k => allSeeds (k+217)) = true := by decide +kernel
theorem checked225 : allBelow 8 (fun k => allSeeds (k+225)) = true := by decide +kernel
theorem checked233 : allBelow 8 (fun k => allSeeds (k+233)) = true := by decide +kernel
theorem checked241 : allBelow 8 (fun k => allSeeds (k+241)) = true := by decide +kernel
theorem checked249 : allBelow 8 (fun k => allSeeds (k+249)) = true := by decide +kernel
theorem checked257 : allBelow 8 (fun k => allSeeds (k+257)) = true := by decide +kernel
theorem checked265 : allBelow 8 (fun k => allSeeds (k+265)) = true := by decide +kernel
theorem checked273 : allBelow 8 (fun k => allSeeds (k+273)) = true := by decide +kernel
theorem checked281 : allBelow 8 (fun k => allSeeds (k+281)) = true := by decide +kernel

end IMark.Small
