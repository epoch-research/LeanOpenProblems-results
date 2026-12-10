import FormalConjecturesUtil

/-! # A graph incidence estimate with a cell decomposition of the query side -/

namespace Erdos1083.GridZones
open Finset

/-- At most `H` first incidences per row (one per occupied zone).  Each
further incidence costs a pair of different query points in one zone. -/
theorem sum_neighbors {ρ σ κ : Type*} [DecidableEq κ] [DecidableEq σ] (R : Finset ρ)
    (D : Finset σ) (N : ρ → Finset σ) (cell : σ → κ) (H W C : ℕ)
    (hD : ∀ r∈R, N r ⊆ D) (hocc : ∀r∈R, ((N r).image cell).card ≤ H)
    (hsize : ∀ p∈D,(D.filter (fun q => cell q=cell p)).card ≤ W)
    (hcode : ∀ p∈D,∀ q∈D,p≠q → cell p=cell q →
      (R.filter (fun r => p∈N r ∧ q∈N r)).card≤C) :
    ∑ r∈R,(N r).card ≤ R.card*H + D.card*W*C := by
  classical
  let T := (D ×ˢ D).filter (fun p => p.1 ≠ p.2 ∧ cell p.1=cell p.2)
  have hT (p q) : (p,q)∈T ↔ p∈D ∧ q∈D ∧ p≠q ∧ cell p=cell q := by simp [T,and_assoc]
  let hit (r : ρ) (p : σ × σ) := p.1 ∈ N r ∧ p.2 ∈ N r
  let T' (r : ρ) := T.filter (hit r)
  have rows (r) (hr:r∈R) : (N r).card ≤ H + (T' r).card := by
    let I := (T' r).image Prod.fst
    let U := N r \ I
    have sub (p) (hp:p∈I) : p∈N r := by
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp hq).2.1
    have hsmall : U.card ≤ ((N r).image cell).card := by
      apply card_le_card_of_injOn cell
      · exact fun x hx => mem_image_of_mem _ (mem_sdiff.mp hx).1
      · intro x hx y hy h
        by_contra! hn
        have ex := (Finset.mem_sdiff.mp (show x∈U from hx)).1
        have ey := (Finset.mem_sdiff.mp (show y∈U from hy)).1
        apply (mem_sdiff.mp hx).2
        have hxy := (hT x y).mpr ⟨hD r hr ex,hD r hr ey,hn,h⟩
        exact mem_image.mpr ⟨(x,y), mem_filter.mpr ⟨hxy,ex,ey⟩,rfl⟩
    calc (N r).card = U.card + I.card := (card_sdiff_add_card_eq_card sub).symm
         _ ≤ H+(T' r).card := add_le_add (hsmall.trans (hocc _ hr)) card_image_le
  have hsum : ∑ r∈R,(T' r).card ≤ T.card*C := by
    calc ∑ r∈R,(T' r).card = ∑ r∈R,∑ p∈T,if hit r p then 1 else 0 := by
          exact sum_congr rfl fun r _ => (Finset.sum_boole (R:=ℕ) (hit r) T).symm
         _ = ∑ p∈T,∑ r∈R,if hit r p then 1 else 0 := sum_comm
         _ ≤ ∑ _p∈T,C := by
           apply sum_le_sum
           rintro ⟨p,q⟩ hp
           obtain ⟨h1,h2,h3,h4⟩ := (hT p q).mp hp
           simpa [hit] using hcode p h1 q h2 h3 h4
         _ = _ := by simp
  have hcount : T.card ≤ W * D.card := by
    apply card_le_mul_card_image_of_maps_to (f:=Prod.fst) (fun ⟨p,q⟩ hp => ((hT p q).mp hp).1) W
    intro p hp
    apply le_trans _ (hsize p hp)
    apply card_le_card_of_injOn Prod.snd
    · rintro ⟨i,j⟩ hm
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hm
      obtain ⟨_, hj, _, he⟩ := (hT i j).mp h1
      exact mem_filter.mpr ⟨hj,he.symm.trans (congrArg _ h2)⟩
    · intro x hx y hy h
      exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) h
  calc ∑r∈R, (N r).card ≤ ∑ r∈R,(H+(T' r).card) := sum_le_sum rows
    _ ≤ R.card*H+T.card*C := by simpa [sum_add_distrib] using Nat.add_le_add_left hsum (R.card*H)
    _ ≤ _ := by simpa [mul_comm D.card W] using Nat.add_le_add_left (Nat.mul_le_mul_right C hcount) (R.card*H)

/-- Either order on a finite chain, with a natural-valued rank. -/
def rank {n : ℕ} (up : Bool) (i : Fin n) : ℕ := if up then i.val else n-1-i.val

lemma rank_lt {n} (b : Bool) (i : Fin n) : rank b i < n := by
  cases b <;> simp [rank]; omega

lemma rank_injective {n} (b : Bool) : Function.Injective (@rank n b) := by
  intro x y h
  apply Fin.ext
  cases b <;> simp [rank] at h <;> omega

/-- Consecutive blocks of size `h`, in either order in each coordinate. -/
def cell {n : ℕ} (f g : Bool) (h : ℕ) (p : Fin n × Fin n) := (rank f p.1 / h, rank g p.2 / h)

lemma fiber_size {n} (D : Finset (Fin n×Fin n)) (f g : Bool) (h : ℕ) (hh : 0<h) (p : Fin n×Fin n) :
    (D.filter (fun q => cell f g h q = cell f g h p)).card ≤ h^2 := by
  classical
  let rem (q : Fin n × Fin n) := (rank f q.1 % h,rank g q.2 % h)
  rw [sq, ← card_range h, ← card_product, card_range]
  apply card_le_card_of_injOn rem
  · intro q _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hh),mem_range.mpr (Nat.mod_lt _ hh)⟩
  · intro x hx y hy hxy
    have e := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    obtain ⟨a,b⟩ := Prod.mk.inj e
    obtain ⟨c,d⟩ := Prod.mk.inj hxy
    apply Prod.ext
    · apply rank_injective f
      exact (Nat.mod_add_div _ _).symm.trans ((congrArg₂ (·+·) c (congrArg (h*·) a)).trans (Nat.mod_add_div _ _))
    · apply rank_injective g
      exact (Nat.mod_add_div _ _).symm.trans ((congrArg₂ (·+·) d (congrArg (h*·) b)).trans (Nat.mod_add_div _ _))

/-- A monotone set of positions reaches only linearly many block pairs. -/
lemma slots {n : ℕ} (D : Finset (Fin n × Fin n)) (f g : Bool) (h : ℕ)
    (hc : ∀ p∈D,∀q∈D,
      (rank f p.1 ≤ rank f q.1 ∧ rank g p.2 ≤ rank g q.2) ∨
      (rank f q.1 ≤ rank f p.1 ∧ rank g q.2 ≤ rank g p.2)) :
    (D.image (cell f g h)).card ≤ 2*(n/h)+1 := by
  classical
  rw [←card_range (2*(n/h)+1)]
  apply card_le_card_of_injOn (fun p : ℕ×ℕ => p.1+p.2)
  · intro y hy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    have b1 := Nat.div_le_div_right (rank_lt f p.1).le (c:=h)
    have b2 := Nat.div_le_div_right (rank_lt g p.2).le (c:=h)
    apply mem_range.mpr
    change rank f p.1/h + rank g p.2/h < _
    omega
  · intro a ha b hb he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    change rank f p.1/h+rank g p.2/h=rank f q.1/h+rank g q.2/h at he
    rcases hc p hp q hq with ⟨e1,e2⟩ | ⟨e1,e2⟩ <;>
      have z1 := Nat.div_le_div_right e1 (c:=h) <;>
      have z2 := Nat.div_le_div_right e2 (c:=h) <;>
      apply Prod.ext <;> dsimp [cell] <;> omega

end Erdos1083.GridZones
