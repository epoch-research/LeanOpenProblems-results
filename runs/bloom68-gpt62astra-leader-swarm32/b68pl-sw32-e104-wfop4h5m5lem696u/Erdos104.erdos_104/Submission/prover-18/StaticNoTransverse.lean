import Submission.CatalogCertificate
import Submission.ClipCertificate
import Submission.PhysicalFrame
import Submission.StaticLineLaw

/-! # Uniform one-polar-direction obstruction on genuine diagrams

The sole nonlocal geometric assumption is the static-role quota. The ordinary
placement may be unrelated to the valued-field coordinates except for sharing
all true mark labels and their three flags. The size cutoffs are uniform in
all fields, role sets and masks in the indicated universes.
-/
open Finset
open scoped Classical
namespace Erdos104.NativePrefix
open PrefixGeometry ModalExtraction
universe f g e a b c

/-- Every sufficiently large-width transverse family is sparse on its genuine
marks. The width `n` may be larger than all three active role counts. -/
theorem static_sparse (hs : RationalQuota.Static ℝ) (d j:ℕ) (hd : 0 < d) :
    ∃N : ℕ, ∀{F:Type f} {G:Type g} [Field F] [LinearOrderedCommGroupWithZero G] (v : Valuation F G) [CharZero (K v)]
      {E:Type e} {A:Type a} {B:Type b} {C:Type c} (M:Finset E) (a:E→A) (b:E→B) (c:E→C),
      PairCap M a b d → PairCap M a c d → PairCap M b c d → Actual (ℝ×ℝ) CartesianHit M a b c → Transverse v M a b c →
      ∀n, N≤n → max (M.image a).card (max (M.image b).card (M.image c).card)≤n → j*M.card≤n^2 := by
  classical
  have law : LinearQuery.Law.{0,f} (ℝ×ℝ) CartesianHit d := LinearQuery.static_law ℝ hs d
  obtain ⟨N,H⟩ := uniform.{0,f,g,e,b,c,a} hd law (catalog_certificate hd) (fun Q hQ h=>clip_certificate d h hQ) j
  refine ⟨N,?_⟩
  intro F G _ _ v _ E A B C M aa bb cc ab ac bc Y ht n hn hw
  obtain ⟨R,hM,ha,hb,hc,cap,⟨Y'⟩⟩ := calibrate ab ac bc Y ht
  let w : Shelf.{0,f,g,e,b,c,a} (ℝ×ℝ) CartesianHit d := {
    F:=F,G:=G,field:=inferInstance,group:=inferInstance,v:=v,
    zeroChar:=inferInstance, E:=E,A:=B,B:=C,C:=A,row:=R,cap:=cap,physical:=Y'}
  have wn : w.row.width w.row.M≤n := by dsimp only [w,Row.width]; rw [hM,ha,hb,hc]; omega
  simpa only [w,hM] using H w n hn wn

/-- A transverse terminal selection whose mark count times `J` exceeds the
fixed threshold cannot have `width² ≤ J * marks`, even if the original ambient
family was much larger. -/
theorem static_no_peak (hs : RationalQuota.Static ℝ) (d J : ℕ) (hd : 0 < d) :
    ∃N:ℕ,∀{F:Type f}{G:Type g}[Field F][LinearOrderedCommGroupWithZero G](v:Valuation F G)[CharZero (K v)]
      {E:Type e}{A:Type a}{B:Type b}{C:Type c}(M:Finset E)(a:E→A)(b:E→B)(c:E→C),
      PairCap M a b d → PairCap M a c d → PairCap M b c d → Actual (ℝ×ℝ) CartesianHit M a b c → Transverse v M a b c →
      (max (M.image a).card (max (M.image b).card (M.image c).card))^2≤J*M.card → J*M.card≤N^2 :=
  no_peak hd (LinearQuery.static_law ℝ hs d) (catalog_certificate hd) (fun Q hQ h=>clip_certificate d h hQ) J
end Erdos104.NativePrefix
