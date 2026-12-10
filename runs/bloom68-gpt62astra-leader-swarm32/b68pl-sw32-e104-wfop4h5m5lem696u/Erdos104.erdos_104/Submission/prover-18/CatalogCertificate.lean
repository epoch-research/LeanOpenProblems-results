import Submission.PrefixQuota
import Submission.ShearQuota

/-! The fixed-direction quota for the family of all native shelf rows. -/

namespace Erdos104.NativePrefix

theorem catalog_certificate.{uP,uF,uG,uE,uA,uB,uC}
    {P : Type uP} {Hit : P → P → Prop} {d : ℕ} (hd : 0 < d) :
    CatalogFixed.{uP,uF,uG,uE,uA,uB,uC} (P := P) (Hit := Hit) (d := d) := by
  classical
  let S := Shelf.{uP,uF,uG,uE,uA,uB,uC} P Hit d
  let _ : (w : S) → Field w.F := fun w => w.field
  let _ : (w : S) → LinearOrderedCommGroupWithZero w.G := fun w => w.group
  let _ : (w : S) → CharZero (PrefixGeometry.K w.v) := fun w => w.zeroChar
  intro vert
  obtain ⟨Q, _, sparse, fixed⟩ := PrefixQuota.fixed_of_verticals
    (fun w : S => w.row.D) (fun w => w.row.M) hd
    (fun w => ⟨w.cap.1, w.cap.2.1, w.cap.2.2⟩)
    (fun w => w.row.inj) (fun w => w.row.jets) (fun w => w.row.transverse) vert
  exact ⟨Q, sparse, fixed⟩

end Erdos104.NativePrefix
