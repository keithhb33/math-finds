import SmallData

namespace IMark.Small

set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem checked577 : allBelow 8 (fun k => allSeeds (k+577)) = true := by decide +kernel
theorem checked585 : allBelow 8 (fun k => allSeeds (k+585)) = true := by decide +kernel
theorem checked593 : allBelow 8 (fun k => allSeeds (k+593)) = true := by decide +kernel
theorem checked601 : allBelow 8 (fun k => allSeeds (k+601)) = true := by decide +kernel
theorem checked609 : allBelow 8 (fun k => allSeeds (k+609)) = true := by decide +kernel
theorem checked617 : allBelow 8 (fun k => allSeeds (k+617)) = true := by decide +kernel
theorem checked625 : allBelow 8 (fun k => allSeeds (k+625)) = true := by decide +kernel
theorem checked633 : allBelow 8 (fun k => allSeeds (k+633)) = true := by decide +kernel
theorem checked641 : allBelow 7 (fun k => allSeeds (k+641)) = true := by decide +kernel

end IMark.Small
