import Submission.Occ17

/-! Mixed-radix quotient projections and candidate-address bounds. -/

namespace Erdos66.Occ17
open Finset

@[simp] theorem mem_pack {m z : ℕ} {A B : Finset ℕ} :
    z ∈ pack m A B ↔ ∃ q ∈ B, ∃ r ∈ A, m*q+r=z := by
  constructor
  · intro hz
    obtain ⟨⟨q,r⟩, hqr, h⟩ := mem_image.1 hz
    exact ⟨q,(mem_product.1 hqr).1,r,(mem_product.1 hqr).2,h⟩
  · rintro ⟨q,hq,r,hr,h⟩
    exact mem_image.2 ⟨(q,r), mem_product.2 ⟨hq,hr⟩, h⟩

theorem pack_assoc (m b : ℕ) (A B D : Finset ℕ) :
    pack m A (pack b B D) = pack (m*b) (pack m A B) D := by
  ext z
  simp only [mem_pack]
  constructor
  · rintro ⟨_,⟨q,hq,w,hw,rfl⟩,r,hr,rfl⟩
    refine ⟨q,hq,m*w+r,⟨w,hw,r,hr,rfl⟩,?_⟩
    ring
  · rintro ⟨q,hq,_,⟨w,hw,r,hr,rfl⟩,rfl⟩
    refine ⟨b*q+w,⟨q,hq,w,hw,rfl⟩,r,hr,?_⟩
    ring

/-- Place value of the first digit above the whole word. -/
def span (cs : List DigitChart) : ℕ := (cs.map DigitChart.radix).prod

@[simp] theorem span_nil : span [] = 1 := rfl
@[simp] theorem span_cons (c : DigitChart) (cs : List DigitChart) : span (c::cs) = c.radix * span cs := rfl

theorem span_pos (cs : List DigitChart) : 0 < span cs := by
  induction cs with
  | nil => decide
  | cons c cs h => exact Nat.mul_pos c.pos h

theorem bundle_lt {cs : List DigitChart} {x : ℕ} (hx : x ∈ bundle cs) : x < span cs := by
  induction cs generalizing x with
  | nil => simpa [bundle,span] using hx
  | cons c cs ih =>
    obtain ⟨q,hq,r,hr,rfl⟩ := mem_pack.1 hx
    exact calc
      c.radix*q+r < c.radix*q+c.radix := Nat.add_lt_add_left (c.fit r hr) _
      _ = c.radix*(q+1) := (Nat.mul_succ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (ih hq)

theorem bundle_append (cs ds : List DigitChart) :
    bundle (cs++ds) = pack (span cs) (bundle cs) (bundle ds) := by
  induction cs with
  | nil =>
    ext z
    simp [bundle]
  | cons c cs ih =>
    change pack c.radix c.elems (bundle (cs++ds)) = _
    rw [ih, pack_assoc]; rfl

theorem bundle_projections {cs ds : List DigitChart} {x : ℕ} (hx : x ∈ bundle (cs++ds)) :
    x % span cs ∈ bundle cs ∧ x / span cs ∈ bundle ds := by
  rw [bundle_append] at hx
  obtain ⟨q,hq,r,hr,rfl⟩ := mem_pack.1 hx
  simp [Nat.mul_add_div (span_pos cs), Nat.div_eq_of_lt (bundle_lt hr), Nat.mod_eq_of_lt (bundle_lt hr),hr,hq]

/-- Translation preserves the local mass estimate, including when the query crosses the origin. -/
theorem localBound_shift {A : Finset ℕ} {C : ℝ} (hA : LocalBound A C) (t : ℕ) :
    LocalBound (A.image (t+·)) C := by
  classical
  intro a len
  have hsub : A.image (t+·) ∩ Ico a (a+len) ⊆ (A ∩ Ico (a-t) ((a-t)+len)).image (t+·) := by
    intro y hy
    obtain ⟨h₁,h₂⟩ := mem_inter.1 hy
    obtain ⟨x,hx,rfl⟩ := mem_image.1 h₁
    refine mem_image.2 ⟨x, mem_inter.2 ⟨hx, mem_Ico.2 ?_⟩, rfl⟩
    rcases mem_Ico.1 h₂ with ⟨h₁,h₂⟩
    omega
  have hcard := (card_le_card hsub).trans card_image_le
  exact le_trans (by exact_mod_cast hcard) (hA _ _)

/-- Positions outside an active word: lower residue and upper quotient. -/
def key (L U x : ℕ) : ℕ × ℕ := (x % L, x / U)

/-- When a word is complemented to a fixed total, the lower residue is fixed by its
partner, and each partner quotient permits at most two upper quotient values. -/
private theorem key_cover (S D : Finset ℕ) (n lo top r : ℕ)
    (hcon : ∀ x ∈ S, x ≤ n) (hl : ∀ x ∈ S, x%lo = r)
    (hd : ∀ x ∈ S, (n-x)/top ∈ D) :
    (S.image (key lo top)).card ≤ 2*D.card := by
  classical
  have hsub : S.image (key lo top) ⊆
      (D.image fun y => (r,n/top-y)) ∪ (D.image fun y => (r,n/top-y-1)) := by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.1 hk
    let y := n-x
    have hsum : x+y=n := by dsimp [y]; have := hcon x hx; omega
    have hA := Nat.div_add_div_le_add_div (x:=x) (y:=y) (z:=top)
    have hB := Nat.add_div_le_div_add_div_add_one x y top
    rw [hsum] at hA hB
    have choose (u v w : ℕ) (h₁ : u+v≤w) (h₂ : w≤u+v+1) :
        u=w-v ∨ u=w-v-1 := by omega
    have hc := choose _ _ _ hA hB
    apply mem_union.2
    rcases hc with hc | hc
    · left; refine mem_image.2 ⟨y/top,hd x hx,?_⟩
      simp [key,hl x hx,hc]
    · right; refine mem_image.2 ⟨y/top,hd x hx,?_⟩
      simp [key,hl x hx,hc]
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ D.card+D.card := add_le_add card_image_le card_image_le
    _ = _ := by omega

private theorem mirror_interval {s t n x : ℕ} (hx : x ∈ Ico s (s+t)) (hn : x ≤ n) :
    n-x ∈ Ico (n+1-(s+t)) ((n+1-(s+t))+t) := by
  rcases mem_Ico.1 hx with ⟨h₁,h₂⟩; apply mem_Ico.2; omega

private theorem quotient_window {x a t U : ℕ} (hx : x ∈ Ico a (a+t)) :
    x/U ∈ Ico (a/U) (a/U+(t/U+2)) := by
  rcases mem_Ico.1 hx with ⟨h₁,h₂⟩
  apply mem_Ico.2
  refine ⟨Nat.div_le_div_right h₁, ?_⟩
  have := Nat.add_div_le_div_add_div_add_one a t U
  have := Nat.div_le_div_right (c:=U) h₂.le
  omega

/-- For a *fixed larger macro-key*, the mass of compatible smaller addresses is
bounded by the square root of the smaller top-cell count. `D` is the support of the
larger's upper digit projection; low digits fixed by the larger key force `hl`.
This statement is independent of which powers actually coincide in the two words. -/
theorem key_card_loc (S D : Finset ℕ) (n lo top r s t : ℕ) {C : ℝ}
    (hcon : ∀ x ∈ S, x ≤ n) (hs : ∀ x ∈ S, x ∈ Ico s (s+t))
    (hl : ∀ x ∈ S, x%lo = r) (hd : ∀ x ∈ S, (n-x)/top ∈ D)
    (hD : LocalBound D C) :
    ((S.image (key lo top)).card:ℝ) ≤ 2*C*Real.sqrt (t/top+2 : ℕ) := by
  let a := (n+1-(s+t))/top
  let count := t/top+2
  let E := D ∩ Ico a (a+count)
  have hE : ∀ x ∈ S, (n-x)/top ∈ E := by
    intro x hx
    exact mem_inter.mpr ⟨hd x hx, quotient_window (mirror_interval (hs x hx) (hcon x hx))⟩
  have hcc := key_cover S E n lo top r hcon hl hE
  have hR : ((S.image (key lo top)).card:ℝ) ≤ 2*(E.card:ℝ) := by exact_mod_cast hcc
  have hD' : (E.card:ℝ) ≤ C * Real.sqrt (count:ℝ) := hD a count
  dsimp [count] at hD'
  linarith

private theorem mod_mirror (n x m : ℕ) (hx : x ≤ n) :
    (n-x)%m=(n-(x%m))%m := by
  exact Nat.ModEq.sub_left hx ((Nat.mod_le x m).trans hx) (Nat.mod_modEq x m).symm

/-- A bound in the opposite direction: for a *fixed smaller macro-key*, its high
interval has length at most the larger upper modulus, so `(n-x)/top` has at most
three choices. The possible larger lower residues are bounded by the cardinality
of their digit-quotients once the shared lower prefix has been removed. -/
theorem mirror_key_card (S D : Finset ℕ) (n l L U r s t : ℕ)
    (hU : 0<U) (ht : t≤U) (hcon : ∀ x ∈ S, x≤n) (hs : ∀ x ∈ S, x ∈ Ico s (s+t))
    (hfix : ∀ x ∈ S, (x%L)%l = r) (hproj : ∀ x ∈ S, (x%L)/l ∈ D) :
    (S.image (fun x => key L U (n-x))).card ≤ 3*D.card := by
  classical
  let a := (n+1-(s+t))/U
  let Q := Ico a (a+(t/U+2))
  let R := D.image fun v => (n-(r+l*v))%L
  have hsub : S.image (fun x => key L U (n-x)) ⊆ R ×ˢ Q := by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.1 hk
    apply mem_product.2
    refine ⟨mem_image.2 ⟨(x%L)/l,hproj x hx,?_⟩,quotient_window (mirror_interval (hs x hx) (hcon x hx))⟩
    dsimp [key]
    rw [←hfix x hx,Nat.mod_add_div,←mod_mirror n x L (hcon x hx)]
  have hQ : Q.card ≤ 3 := by
    have hh : t/U ≤ 1 := (Nat.div_le_div_right ht).trans_eq (Nat.div_self hU)
    simpa [Q] using (show t/U+2 ≤ 3 by omega)
  calc
    _ ≤ _ := card_le_card hsub
    _ = R.card*Q.card := card_product _ _
    _ ≤ D.card*3 := Nat.mul_le_mul card_image_le hQ
    _ = _ := Nat.mul_comm _ _

/-- Inactive lower coordinates typically force the lower residue for `key_card_loc`.
No assumption on divisibility of the macros' upper boundaries is needed here. -/
theorem mirror_mod_eq_of_lower {n x r L l : ℕ} (hx : x ≤ n)
    (hy : (n-x)%L=r) (hl : l ∣ L) : x%l=(n-r)%l := by
  have hy' : n-(n-x) ≡ n-r [MOD l] := Nat.ModEq.sub_left (Nat.sub_le _ _)
    (by rw [←hy]; exact (Nat.mod_le _ _).trans (Nat.sub_le n x))
    ((Nat.mod_modEq (n-x) L).symm.of_dvd hl |>.trans (show (n-x)%L ≡ r [MOD l] by rw [hy]))
  have hback : n-(n-x)=x := by omega
  rw [hback] at hy'; exact hy'

end Erdos66.Occ17
