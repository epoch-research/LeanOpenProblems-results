import Submission.E66ProfileWidth
import Submission.E66Policy

/-! The actual installed f126 policy and a raw width estimate at every
neighboring pair, without assumptions on disjointness or slot alignment of
its extra/halo/top reads. -/
set_option autoImplicit false
noncomputable section
namespace E66ProfilePhysical
open E66Layout E66Cohort E66Certificate Finset Filter
open scoped Classical
variable {req : Requests} (F : Factory req) (z : Policy) (mon : ℕ → Finset Link) (span : ℕ → ℕ)

def installed : Policy := {z with active := E66Policy.active F.schedule.layout mon, extra := E66Policy.extra F.schedule.layout mon span}

theorem physical_installed : F.physical (installed F z mon span)=E66Policy.install mon span (F.physical z) := rfl

theorem installed_bound : ∀ᶠ k : ℕ in atTop, ∀ τ : Shift, let P := E66Policy.install mon span (F.physical z)
    ((band k).image (fun n => (((near P n k ∩ (P.host τ).pool n).filter (Predicate.smooth P (Predicate.collision P) n)).image ((P.host τ).edge n)))).card  ≤  budget F (installed F z mon span) k := physical_bound F (installed F z mon span)

def widthAt (s : ℕ) := max (F.width (F.schedule.roundOf s)) (F.width (F.schedule.roundOf s+1))

theorem widthAt_le {s : ℕ} {e : Link} (he : e∈(F.schedule.layout s).links) : e.bits  ≤  widthAt F s := by
  rcases F.seen_link he with h|h <;> rw [h]; exacts [le_max_left ..,le_max_right ..]

private theorem change_cap (s : ℕ) : (E66Policy.changed F.schedule.layout s).card ≤ 4 := by
  have h : ((F.schedule.layout s).links \ (F.schedule.layout (s-1)).links).card  ≤  2 := by
    cases s with
    | zero => simp
    | succ t => exact (F.schedule.layout_change t).born
  exact (card_union_le ..).trans (Nat.add_le_add h (F.schedule.layout_change s).retired)

private theorem diff_cap {s t : ℕ} (hs : s ≤ t+1) (ht : t ≤ s+1) : ((F.schedule.layout s).links \ (F.schedule.layout t).links).card ≤ 2 := by
  rcases (show s=t ∨ s=t+1 ∨ t=s+1 by omega) with rfl|rfl|rfl
  · simp
  · exact (F.schedule.layout_change t).born
  · exact (F.schedule.layout_change s).retired

theorem extra_bits (s : ℕ) {u : Slot} (hu : u∈E66Policy.extra F.schedule.layout mon span s) : u.bits ≤ max (widthAt F s) (span s) := by
  rcases mem_insert.mp hu with rfl|hu
  · apply le_trans _ (le_max_right ..); change 2*(F.schedule.layout s).half - (2*(F.schedule.layout s).half-span s) ≤ span s; omega
  · rcases mem_union.mp hu with hx|hy
    · obtain ⟨e,he,rfl⟩ := mem_image.mp hx; exact (widthAt_le F (mem_inter.mp he).1).trans (le_max_left ..)
    · obtain ⟨e,he,rfl⟩ := mem_image.mp hy; exact (widthAt_le F (mem_inter.mp he).1).trans (le_max_left ..)

theorem installed_raw {s t monCap : ℕ} (hs : s ≤ t+1) (ht : t ≤ s+1) (hmon : ∀ v, (mon v).card ≤ monCap) :
    let A := chart F (installed F z mon span) s t
    let W := max (widthAt F s) (widthAt F t)
    let V := max A.tagBits (max W (max (span s) (span t)))
    A.raw.card  ≤  2*((2 + 2*(monCap+4))*W + (2*(6*(monCap+4)+1)+1)*(V+2*W)) := by
  dsimp only
  let A := chart F (installed F z mon span) s t
  let W := max (widthAt F s) (widthAt F t)
  let V := max A.tagBits (max W (max (span s) (span t)))
  have hX (i : ℕ) : (A.P.extra i).card  ≤  6*(monCap+4)+1 := E66Policy.extra_count F.schedule.layout mon span i hmon (change_cap F)
  have hread : A.reads.card  ≤  2*(6*(monCap+4)+1)+1 := by
    apply (card_insert_le ..).trans
    exact Nat.add_le_add_right ((card_union_le ..).trans (by simpa [two_mul] using Nat.add_le_add (hX s) (hX t))) _
  have hbits (u : Slot) (hu : u∈A.reads) : u.bits  ≤  V := by
    rcases mem_insert.mp hu with rfl|hu
    · exact le_max_left ..
    rcases mem_union.mp hu with hu|hu
    · have h := extra_bits F mon span s hu; dsimp only [W,V]; omega
    · have h := extra_bits F mon span t hu; dsimp only [W,V]; omega
  have hwread : (∑ v∈A.reads, (v.bits+2*W))  ≤  (2*(6*(monCap+4)+1)+1)*(V+2*W) :=
    (sum_le_card_nsmul A.reads _ _ (fun v hv => Nat.add_le_add_right (hbits v hv) _)).trans (Nat.mul_le_mul_right _ hread)
  have hA (i : ℕ) : (A.P.active i).card ≤ monCap+4 := (card_union_le ..).trans (Nat.add_le_add (hmon i) (change_cap F i))
  have finish (i j : ℕ) (hij : (i=s ∧ j=t) ∨ (i=t ∧ j=s)) (hbig : A.topBits=A.lg i) (hW : widthAt F i ≤ W) :
      A.raw.card  ≤  2*((2+2*(monCap+4))*W+(2*(6*(monCap+4)+1)+1)*(V+2*W)) := by
    have h := A.raw_bound (W:=W) hij (F.schedule.layout_regular s) (F.schedule.layout_regular i) hbig.ge (fun _ he => (widthAt_le F he).trans hW)
    rw [hbig,Nat.sub_self,Nat.zero_add] at h
    have cap : ((A.P.layout i).links \ (A.P.layout j).links).card  ≤  2 := by
      rcases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩; exacts [diff_cap F hs ht,diff_cap F ht hs]
    apply h.trans; apply Nat.mul_le_mul_left; apply Nat.add_le_add _ hwread; apply Nat.mul_le_mul_right
    have h₁ := hA A.l; have h₂ := hA A.r; omega
  rcases le_total (A.lg s) (A.lg t) with hi|hi
  · exact finish t s (Or.inr ⟨rfl,rfl⟩) (max_eq_right hi) (le_max_right ..)
  · exact finish s t (Or.inl ⟨rfl,rfl⟩) (max_eq_left hi) (le_max_left ..)

end E66ProfilePhysical
