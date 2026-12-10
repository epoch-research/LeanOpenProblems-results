import Submission.FanPeak
import Submission.FanMono
import Submission.FanGeometry

/-! # Exclusion of the fan from characteristic-two affine polarity blowups -/
namespace Erdos713.Fan
open SimpleGraph Filter Fintype

lemma card_clone (r : ℕ) : Fintype.card (Clone r) = s r + 1 := by
  rw [← Fintype.card_congr (Clone.proxyTypeEquiv r)]
  have ho : Fintype.card OddSlot = 32 := by decide
  have hg : Fintype.card Guard = 15 := by decide
  have hb : Fintype.card Bundle = 9 := by decide
  simp [Fintype.card_sigma, ho, hg, hb, EvenSlot, s]
  ring

open scoped Classical in
private lemma fiber_cap {A P : Type*} [Fintype A] {s : ℕ} {F : A → P × Fin s}
    (hf : Function.Injective F) (v : P) : Fintype.card {a : A // (F a).1 = v} ≤ s := by
  classical
  simpa using Fintype.card_le_of_injective (fun a : {a : A // (F a).1 = v} ↦ (F a.1).2)
    (fun a b h ↦ Subtype.ext (hf (Prod.ext (a.2.trans b.2.symm) h)))

open scoped Classical in
private lemma fork {P : Type*} [Fintype P] {r : ℕ} (hs : s r < 2 * h r)
    (R : Right r → P) (hc : ∀ v, Fintype.card {x : Right r // R x=v} ≤ s r)
    {g₁ g₂ : Guard} (hd : g₁ ≠ g₂)
    (he : ∀ i j i' j', R (.fan (g₁,i) j) = R (.fan (g₂,i') j')) : False := by
  have hp : 0 < t r * m₀ r := by change 0 < h r; omega
  let i₀ : Fin (t r) := ⟨0,Nat.pos_of_mul_pos_right hp⟩
  let j₀ : Fin (m₀ r) := ⟨0,Nat.pos_of_mul_pos_left hp⟩
  let z := R (.fan (g₁,i₀) j₀)
  let f : Fin 2 × (Fin (t r) × Fin (m₀ r)) → {x : Right r // R x=z} := fun (k,i,j) ↦
    if k=0 then ⟨.fan (g₁,i) j,(he i j i₀ j₀).trans (he i₀ j₀ i₀ j₀).symm⟩
    else ⟨.fan (g₂,i) j,(he i₀ j₀ i j).symm⟩
  have hfinj : Function.Injective f := by
    rintro ⟨k,i,j⟩ ⟨l,i',j'⟩ h
    have := congrArg Subtype.val h
    fin_cases k <;> fin_cases l <;> simp_all [f]
  have hh := (Fintype.card_le_of_injective f hfinj).trans (hc z)
  simp [h, Fintype.card_prod] at hs hh
  omega

open scoped Classical in
/-- For sufficiently large fan parameters, a projection merging two row labels violates
one of the two auxiliary guards or the capacity of a single point fiber. -/
private lemma rows_separate {P : Type*} [Fintype P] {r : ℕ} (hs : s r < 2 * h r)
    (I : P → P → Prop) (hu : ∀ {p q l l'}, p≠q → I p l → I q l → I p l' → I q l' → l=l')
    (B : Bundle → P) (R : Right r → P)
    (hc : ∀ v, Fintype.card {x : Right r // R x=v} ≤ s r)
    (hn : ¬ ∃ v, ∀ i, B i = v)
    (hi : ∀ (g : Guard) i j, I (B (.inl (rowOf g))) (R (.fan (g,i) j)) ∧
                     I (B (.inr (colOf g))) (R (.fan (g,i) j))) : Function.Injective (B ∘ Sum.inl) := by
  have same (g k : Guard) (hne : g ≠ k)
      (hp : B (.inl (rowOf g)) = B (.inl (rowOf k)))
      (hq : B (.inr (colOf g)) = B (.inr (colOf k))) : B (.inl (rowOf g)) = B (.inr (colOf g)) := by
    by_contra! hh
    apply fork hs R hc hne
    intro i j i' j'
    exact hu hh (hi g i j).1 (hi g i j).2 (hp ▸ (hi k i' j').1) (hq ▸ (hi k i' j').2)
  intro i j he
  by_contra! hd
  let v := B (.inl i)
  have Z (z : Col) (hzi : isGuard i z=true) (hzj : isGuard j z=true) : B (.inr z) = v := by
    apply (same ⟨(i,z),hzi⟩ ⟨(j,z),hzj⟩ (fun h ↦ hd (congrArg rowOf h)) he rfl).symm
  have hz₁ := Z .z₁ (by cases i <;> rfl) (by cases j <;> rfl)
  have hz₂ := Z .z₂ (by cases i <;> rfl) (by cases j <;> rfl)
  have rows (k : Row) : B (.inl k) = v := by
    let g₁ : Guard := ⟨(k,.z₁),by cases k <;> rfl⟩
    let g₂ : Guard := ⟨(k,.z₂),by cases k <;> rfl⟩
    exact (same g₁ g₂ (fun h ↦ (by decide : Col.z₁ ≠ .z₂) (congrArg colOf h)) rfl
      (hz₁.trans hz₂.symm)).trans hz₁
  have hw : B (.inr Col.w) = v := by
    let a : Guard := ⟨(.b,.w),rfl⟩
    let b : Guard := ⟨(.c,.w),rfl⟩
    exact (same a b (fun h ↦ (by decide : Row.b ≠ .c) (congrArg rowOf h)) ((rows .b).trans (rows .c).symm) rfl).symm.trans (rows .b)
  apply hn ⟨v, ?_⟩
  rintro (k|k)
  · exact rows k
  · cases k <;> assumption

open scoped Classical in
/-- The projective obstruction is realized already by an affine chart. -/
theorem coordinate_free {r : ℕ} (hr : 0 < r) (hs : s r < 2 * h r) : CoordinateFree r := by
  classical
  intro K _ _ _ hcopy
  obtain ⟨f⟩ := hcopy
  let L (a : Clone r) := (f (.inl a)).1
  let R (b : Right r) := (f (.inr b)).1
  have hi (a : Clone r) (b : Right r) (h : rel a b) : Inc (L a) (R b) := (f.toHom.map_rel ((adj_lr a b).mpr h)).2
  have hc (v) : Fintype.card {x : Right r // R x=v} ≤ s r :=
    by convert! fiber_cap (F:=fun x ↦ f (.inr x)) (f.injective.comp Sum.inr_injective) v
  let B (b : Bundle) := L (.anchor b)
  have hm (x : Clone r) : L x = B x.owner := by apply bundle_mono hr Inc join_unique L R hi _ x; intro v; convert! hc v
  have hn : ¬ ∃ v, ∀ i, B i = v := by
    rintro ⟨v,hv⟩
    have hlt : Fintype.card (Clone r) ≤ s r := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (fun x : Clone r ↦ (f (.inl x)).2)
        (fun a b h ↦ Sum.inl.inj (f.injective (Prod.ext ((hm a).trans ((hv _).trans ((hm b).trans (hv _)).symm)) h)))
    rw [card_clone] at hlt; omega
  have hguard (g : Guard) i j : Inc (B (.inl (rowOf g))) (R (.fan (g,i) j)) ∧
        Inc (B (.inr (colOf g))) (R (.fan (g,i) j)) := by
    constructor
    · exact hm (.odd (.guard g)) ▸ hi _ _ (show rel (.odd (.guard g)) (.fan (g,i) j) from Or.inl rfl)
    · exact hm (.even (g,i)) ▸ hi _ _ (show rel (.even (g,i)) (.fan (g,i) j) from Or.inr rfl)
  have hsrow := rows_separate hs Inc join_unique B R (fun v ↦ by convert! hc v) hn hguard
  have hline (i j) (h : rowInc i j = true) : Inc (B (.inl i)) (R (.line j)) := by
    let z : Flag := ⟨(i,j),h⟩
    exact hm (.odd (.flag z)) ▸ hi _ _ (show rel (.odd (.flag z)) (.line j) from Or.inl ⟨z,rfl,rfl⟩)
  have hw (j) (h : hasW j = true) : Inc (B (.inr .w)) (R (.line j)) :=
    hm (.odd .w₀) ▸ hi _ _ (show rel (.odd .w₀) (.line j) from Or.inr ⟨h,rfl⟩)
  obtain ⟨i,j,hd,gi,gj,_,_,hg⟩ := collinear_guard (B ∘ .inl) (B (.inr .w)) (fun j ↦ R (.line j)) hsrow hline hw
  let a : Guard := ⟨(i,.w),gi⟩
  let b : Guard := ⟨(j,.w),gj⟩
  exact fork hs R (fun v ↦ by convert! hc v) (g₁:=a) (g₂:=b) (fun h ↦ hd (congrArg rowOf h)) (fun k l k' l' ↦
    hg _ _ (hguard a k l).1 (hguard a k l).2 (hguard b k' l').1 (hguard b k' l').2)

/-- Eventually the guard pairs exceed the fiber budget. -/
theorem eventually_coordinate_free : ∀ᶠ r : ℕ in atTop, CoordinateFree r := by
  filter_upwards [eventually_ge_atTop 10] with r hr
  apply coordinate_free (by omega)
  dsimp [h, s, m₀, t]; nlinarith [show r^2 ≥ 10*r by nlinarith [Nat.mul_le_mul_right r hr],
    Nat.mul_le_mul_left (r*r) hr]

end Erdos713.Fan
