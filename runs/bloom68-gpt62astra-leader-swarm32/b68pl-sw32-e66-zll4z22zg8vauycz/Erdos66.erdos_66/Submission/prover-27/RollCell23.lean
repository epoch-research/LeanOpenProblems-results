import Submission.Local

/-! # Local radix, key and chart predicates for ordered-pair profiles. -/
namespace Erdos66.Roll
open Finset
open scoped Classical
variable (M : Model)

def Model.dig23 (c a : ℕ) := M.block c a % M.rad c

def Model.cellOK23 (c i : ℕ) (T : ℕ × ℕ × ℕ) (z : ℕ) : Prop :=
  let X := z / M.b c % M.p c
  let Y := z / (M.b c * M.p c * M.b c) % M.p c
  (Y * M.slope c i) % M.p c = X^2 % M.p c ∧
    (z % M.b c, z / (M.b c * M.p c) % M.b c, M.hue c i X) = T

def Model.ktag23 (t : ℕ) (i : Key) (c : ℕ) : ℕ × ℕ × ℕ :=
  (i.tags[c - M.left t]?).getD (0,0,0)

/-- A single carry-channel input-output count. These are the local entries required
for the common-block product. -/
noncomputable def Model.kern23 (c n i j : ℕ) (u v : ℕ × ℕ × ℕ) (cin cout : ℕ) : ℕ :=
  (univ.filter fun e : Fin (M.rad c) × Fin (M.rad c) ↦
    e.1.val+e.2.val+cin = M.dig23 c n + M.rad c * cout ∧
      M.cellOK23 c i u e.1.val ∧ M.cellOK23 c j v e.2.val).card

private theorem digit_mod23 {a F B P : ℕ} (h : B*P ∣ F) : a%F/B%P = a/B%P := by
  rw [←Nat.mod_mul_right_div_self (a%F) B P, Nat.mod_mod_of_dvd _ h, Nat.mod_mul_right_div_self]

theorem Model.cellOK23_dig_eq (c t a : ℕ) (T : ℕ × ℕ × ℕ) :
    M.cellOK23 c (M.label t a) T (M.dig23 c a) ↔
    ((M.y c a * M.slope c (M.label t a)) % M.p c = (M.x c a)^2 % M.p c) ∧ M.tag t c a = T := by
  have h₀ : M.b c ∣ M.rad c := ⟨M.p c*M.b c*M.p c,by unfold Model.rad; ring⟩
  have h₁ : M.b c*M.p c ∣ M.rad c := dvd_pow_self _ (by decide : 2 ≠ 0)
  have h₂ : M.b c*M.p c*M.b c ∣ M.rad c := ⟨M.p c,by unfold Model.rad; ring⟩
  have h₃ : M.b c*M.p c*M.b c*M.p c ∣ M.rad c := ⟨1,by unfold Model.rad; ring⟩
  simp only [cellOK23,dig23,y,x,tag,buf₀,buf₁,digit_mod23 h₃,digit_mod23 h₂,digit_mod23 h₁,
    Nat.mod_mod_of_dvd _ h₀]

/-- Lists of digit tags are equivalent to their componentwise tests on the wall. -/
theorem Model.raw_key_iff23 (t a : ℕ) (i : Key) : M.raw t a ∧ M.key t a = i ↔
    i.t=t ∧ i.lo=a % M.L t ∧ i.hi=a / M.U t ∧ i.tags.length=t-M.left t ∧
    ∀ c ∈ M.wall t, M.cellOK23 c (M.label t a) (M.ktag23 t i c) (M.dig23 c a) := by
  constructor
  · rintro ⟨hr,rfl⟩
    refine ⟨rfl,rfl,rfl,by simp [Model.key],fun c hc ↦ (M.cellOK23_dig_eq ..).mpr ⟨hr _ hc,?_⟩⟩
    obtain ⟨hl,hc'⟩ := mem_Ico.mp hc
    have hlen : c-M.left t<t-M.left t := by omega
    simp [Model.ktag23,Model.key,hlen]
    congr 2; omega
  · rintro ⟨ht,hl,hu,hlen,H⟩
    have H' := fun c hc ↦ (M.cellOK23_dig_eq c t a (M.ktag23 t i c)).mp (H c hc)
    refine ⟨fun c hc ↦ (H' c hc).1,?_⟩
    rcases i with ⟨t',l',u',zs⟩
    simp only at ht hl hu hlen
    subst t'; subst l'; subst u'
    unfold Model.key
    congr 1
    apply List.ext_getElem (by simp [hlen])
    intro j hj hz
    have hj' : j < t-M.left t := by simpa using hj
    have hw : M.left t+j∈M.wall t := mem_Ico.mpr ⟨by omega,by omega⟩
    simpa [Model.ktag23,Nat.add_sub_cancel_left,hz] using (H' _ hw).2

end Erdos66.Roll
