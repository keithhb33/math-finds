import SmallData

namespace IMark.Small

set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem checked361 : allBelow 8 (fun k => allSeeds (k+361)) = true := by decide +kernel
theorem checked369 : allBelow 8 (fun k => allSeeds (k+369)) = true := by decide +kernel
theorem checked377 : allBelow 8 (fun k => allSeeds (k+377)) = true := by decide +kernel
theorem checked385 : allBelow 8 (fun k => allSeeds (k+385)) = true := by decide +kernel
theorem checked393 : allBelow 8 (fun k => allSeeds (k+393)) = true := by decide +kernel
theorem checked401 : allBelow 8 (fun k => allSeeds (k+401)) = true := by decide +kernel
theorem checked409 : allBelow 8 (fun k => allSeeds (k+409)) = true := by decide +kernel
theorem checked417 : allBelow 8 (fun k => allSeeds (k+417)) = true := by decide +kernel
theorem checked425 : allBelow 8 (fun k => allSeeds (k+425)) = true := by decide +kernel

end IMark.Small
