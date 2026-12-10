import Submission.E101.Additive.PacketReadout
import Submission.E101.Additive.PacketNames
import Submission.E101.Additive.PacketFamily

/-! # Contradiction on a single sampled family

The family may contain many extensions of the same input pair. The last
count only uses the image of its designated pair map. -/
noncomputable section
namespace E101.Terminal.Packet
open Pivot Pivot.Role Sampler Finset Filter Set Topology
open scoped Classical

/-- Exactly the negative conclusion of `Sampler.no_private_readouts`. -/
def NoRead (pairs : Finset (ℝ × ℝ)) : Prop := ∀ a b c : ℝ → Vec,
  (pairs.image Prod.fst : Set ℝ).InjOn a → (pairs.image Prod.snd : Set ℝ).InjOn b →
  LineCap ((pairs.image Prod.fst).image a) → (∀ w ∈ pairs, a w.1 + b w.2 = c (w.1+w.2)) → False

private theorem count_finish {O : Type*} [Fintype O] {key : Bank → O → ℝ} {R : Bank → ℝ → Vec}
    (key_sum : ∀ o, key 2 o = key 0 o + key 1 o) (add : ∀ o, R 0 (key 0 o) + R 1 (key 1 o) = R 2 (key 2 o))
    (inj : ∀ b, (Set.range (key b)).InjOn (R b)) (cap : LineCap (univ.image (R 0 ∘ key 0)))
    {pairs : Finset (ℝ × ℝ)} (paired : ∀ w, w ∈ pairs ↔ ∃ o, (key 0 o,key 1 o) = w) (ban : NoRead pairs) : False := by
  have inA : (pairs.image Prod.fst : Set ℝ) ⊆ Set.range (key 0) := by
    rintro t ht; obtain ⟨w,hw,rfl⟩ := mem_image.mp ht; obtain ⟨o,rfl⟩ := (paired w).mp hw; exact ⟨o,rfl⟩
  have inB : (pairs.image Prod.snd : Set ℝ) ⊆ Set.range (key 1) := by
    rintro t ht; obtain ⟨w,hw,rfl⟩ := mem_image.mp ht; obtain ⟨o,rfl⟩ := (paired w).mp hw; exact ⟨o,rfl⟩
  apply ban (R 0) (R 1) (R 2) ((inj 0).mono inA) ((inj 1).mono inB)
  · intro x g hg; refine le_trans (card_le_card ?_) (cap x g hg); intro v hv
    obtain ⟨h,e⟩ := mem_filter.mp hv; obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    obtain ⟨o,rfl⟩ := inA hs; exact mem_filter.mpr ⟨mem_image_of_mem (R 0 ∘ key 0) (mem_univ o),e⟩
  · intro w hw; obtain ⟨o,rfl⟩ := (paired w).mp hw; exact (add o).trans (congrArg (R 2) (key_sum o))

/-- A neighborhood in the original product of named banks, for this fixed
finite crop. Only the first three redraw banks need to be four-capped. -/
theorem family_obstruction {S : Finset ℝ} {r M : ℕ} {z : ℝ} (hz : z ≠ 0) (h1 : z ≠ 1)
    (zS : 0 ∈ S) (symm : ∀ x ∈ S, -x ∈ S) (kill : Kills z S) (e : Triple S ≃ Fin r)
    {N : Role → Type*} [∀ r, Fintype (N r)] {k n : ℕ} (T : Named N z k n)
    (unique : ∀ r, Function.Injective (source T r)) {s u g : Col} (frame : Frame s u g) {B₀ : Finset ℝ}
    (F : Family B₀ (patch T.table B₀ s u g) (column z e 1) (column z e 2) (exception z e) M)
    (a b : Triple S) (ban : NoRead (F.starts.image (fun v => (v ((e a).castAdd r),v (Fin.natAdd r (e b)))))) :
    ∀ᶠ Y in 𝓝 (source T), Realizes T Y → (∀ b, BankCap (Y (role b))) → False := by
  let q (o : F.starts) := values e F.steps o.val
  let p (oi : F.starts × Occ S) := occurrence z (q oi.1) oi.2
  obtain ⟨P⟩ := placement (p := p) unique frame (fun _ => rfl) (fun oi => core_assigned e F oi.1 oi.2)
  have good (o) : MvPolynomial.eval (q o) (gridPoly z S) ≠ 0 := family_good e F o
  have near := named_local_image hz h1 zS symm kill q good (source T) frame.toPhysical
    (fun o i => P.name (o,i)) (fun o i => P.base (o,i)) (fun o i j r => P.shared unique (i := (o,i)) (i' := (o,j)) (r := r))
  filter_upwards [near] with Y model
  intro rows cap
  let i : Occ S := (a,b,0)
  let key (v : Bank) (o : F.starts) := (p (o,i)).eval (start (role v))
  obtain ⟨R,add,_,inj,lc⟩ := synchronized (fun o => p (o,i)) Y (fun o => P.name (o,i)) key
    (fun o v => P.injective ((regular_grid hz h1 (good o)).2 i) (role v))
    (fun _ _ _ eqn => P.shared unique ⟨rfl,rfl,eqn⟩)
    (fun v _ _ eqn => by simpa only [level_low] using P.level_eq (r := role v) eqn) cap
    (fun o => designated_of_columns (model o (fun j => P.marked_names rows (o,j))) i)
  have k0 (o : F.starts) : key 0 o = o.val ((e a).castAdd r) := by simp [key,p,q,i,occurrence,grid,leftStart,offset,values,role,start,Point.eval]
  have k1 (o : F.starts) : key 1 o = o.val (Fin.natAdd r (e b)) := by simp [key,p,q,i,occurrence,grid,rightStart,offset,values,role,start,Point.eval]
  apply count_finish (key := key) (fun _ => rfl) add inj (lc 0) _ ban
  intro w; constructor
  · intro hw; obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact ⟨⟨v,hv⟩,Prod.ext (k0 _) (k1 _)⟩
  · rintro ⟨o,rfl⟩; rw [k0,k1]; exact mem_image_of_mem _ o.property

end E101.Terminal.Packet
