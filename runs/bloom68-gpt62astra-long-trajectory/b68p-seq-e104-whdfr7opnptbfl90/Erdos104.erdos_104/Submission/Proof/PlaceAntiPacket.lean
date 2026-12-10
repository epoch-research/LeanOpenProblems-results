import Submission.Proof.PlaceAntiCount
import Submission.Proof.PlaceAntiRectangle
import Submission.Proof.PlaceOrder

/-! # Closing the signed-packet estimate
There are exactly three possibilities at the charged corner. Each common
reference is paid for on its actual restriction; no chain of jet errors. -/
namespace PlaceAnti
noncomputable section
open SecantZoom PlaceOrder PlaceEqual Finset
open scoped Classical
universe u
variable {K : Type u} [Field K] {T : Table} {C : Clock K} {B : Raw K T}
set_option backward.isDefEq.respectTransparency false

def Raw.perm (B : Raw K T) (σ : ℂ → Equiv.Perm (Fin 3)) : Raw K (PlaceOrder.permute T σ) := ⟨B.site,B.pin,B.inj,fun h hh i => B.bar h hh (σ h i)⟩
def flip (_ : ℂ) := Equiv.swap (0:Fin 3) 1
@[simp] theorem flip0 (h : ℂ) : flip h 0=1 := Equiv.swap_apply_left ..
@[simp] theorem flip1 (h : ℂ) : flip h 1=0 := Equiv.swap_apply_right ..
@[simp] theorem flip2 (h : ℂ) : flip h 2=2 := by simp [flip,Equiv.swap_apply_def]

theorem flip_defect (B : Raw K T) (f) : (B.perm flip).defect f=B.defect f := by simp only [Raw.defect,Raw.pole,Raw.perm,Raw.s,Raw.z,permute,Function.comp_apply,flip0,flip1]; ring

theorem flip_packet (P : Packet C B) : Packet C (B.perm flip) := by
  have x (f i) : (B.perm flip).sp f i=B.sp f (flip f i) := rfl
  constructor
  · intro f hf; have v := P.mark f hf; refine ⟨by rw [x,flip0]; exact v.right,by rw [x,flip1]; exact v.left,by rw [x,flip2]; exact v.high,by rw [flip_defect]; exact v.opp⟩
  · exact P.zx
  · exact P.wy
  · simpa only [Raw.pole,Raw.perm,Raw.s,permute,Function.comp_apply,flip0] using P.pb
  · simpa only [Raw.pole,Raw.perm,Raw.s,permute,Function.comp_apply,flip1] using P.pa

theorem ref_cap (H : Supplies.{u}) {η : ℝ} (hp:0<η) : ∃ L : ℝ, 0≤L ∧ ∀ {K : Type u} [Field K] {C : Clock K} [CharZero C.k] {T : Table} {B : Raw K T}, Packet C B → (∀ f∈T.sites,B.defect f≠0) → ∀ p,
    ((T.sites.filter (Ref C B p)).card:ℝ)≤η*(size T)^2+L := by
  let e := η/3; have ep : 0<e := by dsimp [e]; positivity
  obtain ⟨A,hA,st⟩ := strict_law.{u} H e ep; obtain ⟨M,hM,bal⟩ := balanced_law.{u} H e ep
  refine ⟨2*A+M,by positivity,fun {K} inst {C} cz {T B} P nz p => ?_⟩
  let va f := (G C).Deep (B.depth C f) (B.pole f 0-B.s p.1); let vb f := (G C).Deep (B.depth C f) (B.pole f 1-B.s p.2)
  let vc f := (G C).At (B.depth C f) (B.pole f 0-B.s p.1) ∧ (G C).At (B.depth C f) (B.pole f 1-B.s p.2)
  let R := T.sites.filter va; let S := T.sites.filter vb; let V := T.sites.filter vc
  have hr : R⊆T.sites := filter_subset ..; have hs : S⊆T.sites := filter_subset ..; have hv : V⊆T.sites := filter_subset ..
  have a := cut_bill ep.le st hr ⟨K,inst,C,cz,B.cut hr,B.s p.1,P.cut hr,fun _ hh => nz _ (hr hh),fun _ hh => (mem_filter.mp hh).2⟩
  let B' := (B.cut hs).perm flip; let T' := permute (T.restrict S hs) flip
  have q : StrictRef C B' (B.s p.2) := by
    refine ⟨flip_packet (P.cut hs),fun f hf => ?_,fun f hf => ?_⟩
    · dsimp only [B']; rw [flip_defect]; exact nz _ (hs hf)
    · dsimp only [B',Raw.depth]; rw [flip_defect]; simpa only [vb,Raw.depth,Raw.pole,Raw.s,Raw.perm,Raw.cut,permute,MesoPack.Table.restrict,Function.comp_apply,flip0] using (show vb f from (mem_filter.mp hf).2)
  have b := st T' ⟨K,inst,C,cz,B',_,q⟩
  have b' : (S.card:ℝ)≤e*(size T)^2+A := b.trans (add_le_add_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card (T.used_subset hs))) 2) ep.le) _)
  have c := cut_bill ep.le bal hv ⟨K,inst,C,cz,B.cut hv,B.s p.1,B.s p.2,P.cut hv,fun f hf => ⟨nz f (hv hf),(mem_filter.mp hf).2⟩⟩
  have sub : T.sites.filter (Ref C B p)⊆R∪S∪V := by
    intro f hf; obtain ⟨hh,ha|hb|hc⟩ := mem_filter.mp hf
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hh,ha⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hh,hb⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hh,hc⟩)
  have m : ((T.sites.filter (Ref C B p)).card:ℝ)≤R.card+S.card+V.card := by exact_mod_cast (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  dsimp only [e] at *; linarith only [m,a,b',c]

def ProperPacket (C : Clock K) (B : Raw K T) := Packet C B ∧ ∀ f∈T.sites,B.defect f≠0

theorem proper_law (H : Supplies.{u}) : Law (Model (@ProperPacket.{u})) := by
  intro ε he; let η := ε^4/128; have hp : 0<η := by dsimp [η]; positivity
  obtain ⟨L,hL,cap⟩ := ref_cap.{u} H hp
  refine ⟨L/η,by positivity,fun T ⟨K,inst,C,cz,B,P,nz⟩ => ?_⟩
  by_cases em : T.sites.Nonempty
  · by_cases dense : ε*(size T)^2≤mass T
    · obtain ⟨p,_,lo⟩ := common_references P nz em he.le dense
      have cp := cap P nz p
      have pay : (size T)^2*η≤L := by dsimp only [η] at *; linarith only [lo,cp]
      have m : mass T≤(size T)^2 := by exact_mod_cast T.sites_le
      exact (m.trans ((le_div_iff₀ hp).mpr pay)).trans (le_add_of_nonneg_left (mul_nonneg he.le (sq_nonneg _)))
    · linarith only [not_le.mp dense,div_nonneg hL hp.le]
  · rw [PlaceOrder.mass,not_nonempty_iff_eq_empty.mp em,card_empty,Nat.cast_zero]; positivity

theorem packet_law (H : Supplies.{u}) : Law Packets.{u} := by
  intro ε he; obtain ⟨L,hL,cap⟩ := proper_law.{u} H (ε/2) (half_pos he)
  refine ⟨(3/(ε/2)^2+4)^2+L,by positivity,fun T ⟨K,inst,C,cz,B,P⟩ => ?_⟩
  let S := T.sites.filter (fun f => B.defect f≠0); have hs : S⊆T.sites := filter_subset ..
  have a := cubic_bill (exact_diameters B (two_at C).nz) (half_pos he)
  have b := cut_bill (half_pos he).le cap hs ⟨K,inst,C,cz,B.cut hs,P.cut hs,fun _ hh => (mem_filter.mp hh).2⟩
  have eq : ((T.sites.filter (fun f => B.defect f=0)).card:ℝ)+S.card=mass T := by exact_mod_cast card_filter_add_card_filter_not (s:=T.sites) (fun f => B.defect f=0)
  linarith only [a,b,eq]

theorem slotted_law (H : Supplies.{u}) : Law (Model (@Slotted.{u})) := entry_law (packet_law H)
end
end PlaceAnti
