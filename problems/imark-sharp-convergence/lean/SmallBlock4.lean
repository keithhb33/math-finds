import SmallData

namespace IMark.Small

set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem checked289 : allBelow 8 (fun k => allSeeds (k+289)) = true := by decide +kernel
theorem checked297 : allBelow 8 (fun k => allSeeds (k+297)) = true := by decide +kernel
theorem checked305 : allBelow 8 (fun k => allSeeds (k+305)) = true := by decide +kernel
theorem checked313 : allBelow 8 (fun k => allSeeds (k+313)) = true := by decide +kernel
theorem checked321 : allBelow 8 (fun k => allSeeds (k+321)) = true := by decide +kernel
theorem checked329 : allBelow 8 (fun k => allSeeds (k+329)) = true := by decide +kernel
theorem checked337 : allBelow 8 (fun k => allSeeds (k+337)) = true := by decide +kernel
theorem checked345 : allBelow 8 (fun k => allSeeds (k+345)) = true := by decide +kernel
theorem checked353 : allBelow 8 (fun k => allSeeds (k+353)) = true := by decide +kernel

end IMark.Small
