import Submission.Proof713.AliasMixTests
import Submission.Proof713.AliasMixLoose

/-! The finite placement interface. There are precisely 15 disjoint two-join
sets. The first six row pairs have their actual sampled line as the first join,
and the socket pairs have their loose witnesses in the correct order. -/
open Finset SimpleGraph Function
open scoped Classical
noncomputable section
namespace Erdos713.AliasLow
open Erdos713.Seq Alias
variable {V : Type*} [Fintype V]

private theorem extend2 : ∀ p q : Role, p.point → q.point → p ≠ q → ∃ r, Role.free3 p q r := by decide
private theorem extend1 : ∀ p : Role, p.point → ∃ q, q.point = true ∧ p ≠ q := by decide
private theorem socket_free : ∀ (i : I) (p : Role), p.point → p ≠ .a i → p ≠ .x i →
    Role.free3 (.a i) (.x i) p := by decide
private theorem union_test : ∀ g h : GroupId, g ≠ h →
    Role.free3 (leftPt g) (leftPt h) (rightPt g) ∨ Role.free3 (leftPt g) (rightPt g) (rightPt h) := by decide
private theorem group_points : ∀ g : GroupId,
    (leftPt g).point = true ∧ (rightPt g).point = true ∧ leftPt g ≠ rightPt g := by decide

omit [Fintype V] in
private lemma index_inj {a b : V} (hne : a ≠ b) : Injective (fun j : Fin 2 => if j=0 then a else b) := by
  intro u v he; fin_cases u <;> fin_cases v <;> simp_all [Ne.symm hne]

private lemma assemble (G : SimpleGraph V) (δ : ℝ) (t : ℕ) (hδ : (2*t : ℕ) ≤ δ*Real.sqrt (nv V))
    (f : Role → V) (hf : f ∈ scaffold G δ) (good : ∀ i j k, Role.free3 i j k → (f i,f j,f k) ∉ evil G t) :
    Nonempty (Placement G δ t) := by
  obtain ⟨fits,socks⟩ := (mem_filter.mp hf).2
  have test (i j k) (hh : Role.free3 i j k) := evil_spec G t (good i j k hh)
  have pair (p q : Role) (hp : p.point) (hq : q.point) (hne : p ≠ q) :
      f p ≠ f q ∧ ¬G.Adj (f p) (f q) ∧ cd G (f p) (f q) = 2 := by
    obtain ⟨r,hr⟩ := extend2 p q hp hq hne
    have h := test _ _ _ hr
    exact ⟨fun e => h.1 (Or.inl e),h.2.1,by_contra fun e => h.1 (Or.inr e)⟩
  have typ (p : Role) (hp : p.point) : typical G (f p) := by
    obtain ⟨q,hq,hn⟩ := extend1 p hp; obtain ⟨r,hr⟩ := extend2 p q hp hq hn
    exact (test _ _ _ hr).2.2.2.1
  have nostar (p q r : Role) (hh : Role.free3 p q r) (W : V) (hW : W ∈ common G (f p) (f q))
      (he : G.Adj (f r) W) : False :=
    ((test _ _ _ hh).2.2.2.2 W hW).2 W (mem_common.mpr ⟨(mem_common.mp hW).1,he⟩) (Or.inl rfl)
  have apart (g h : GroupId) (hne : g ≠ h) : Disjoint (joins G f g) (joins G f h) := by
    apply Finset.disjoint_left.mpr; intro W h₁ h₂
    obtain ⟨ha,hx⟩ := mem_common.mp h₁; obtain ⟨ha',hx'⟩ := mem_common.mp h₂
    rcases union_test _ _ hne with hh|hh
    · exact nostar _ _ _ hh W (mem_common.mpr ⟨ha,ha'⟩) hx
    · exact nostar _ _ _ hh W h₁ hx'
  have count (g : GroupId) : (joins G f g).card = 2 := by
    obtain ⟨hl,hr,hn⟩ := group_points g; exact (pair _ _ hl hr hn).2.2
  have sock (i : I) : ∃ w ∈ joins G f (.inl i), ∃ s ∈ joins G f (.inl i), w ≠ s ∧
      δ*Real.sqrt (nv V) < ((nbr G w \ nbr G s).card : ℝ) := (socks i).2.2
  choose w hw s hs hws hgap using sock
  have row (j : Fin 8) : ∃ l ∈ joins G f (.inr j), ∀ z : Fin 6, rowNo z = j → l = f (.m z) := by
    by_cases h : ∃ z : Fin 6, rowNo z = j
    · obtain ⟨z,rfl⟩ := h
      refine ⟨f (.m z),mem_common.mpr ⟨fits _ _ ((Role.near_row _ _).mpr (Or.inl rfl)),
        fits _ _ ((Role.near_row _ _).mpr (Or.inr (Or.inl rfl)))⟩,?_⟩
      intro z' he; have he' : z' = z := Fin.ext (congrArg (fun z : Fin 8 => z.val) he)
      rw [he']
    · obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (joins G f (.inr j)).card by rw [count]; decide)
      exact ⟨l,hl,fun z hz => (h ⟨z,hz⟩).elim⟩
  choose m hm hmrow using row
  have dup (j : Fin 8) : ∃ v ∈ joins G f (.inr j), v ≠ m j :=
    exists_mem_ne (by rw [count]; decide) _
  choose d hd hdm using dup
  let first := Sum.elim w m; let second := Sum.elim s d
  let pin (p : GroupId × Fin 2) := if p.2=0 then first p.1 else second p.1
  have one (g : GroupId) : first g ∈ joins G f g := by cases g with | inl i => exact hw i | inr j => exact hm j
  have two (g : GroupId) : second g ∈ joins G f g := by cases g with | inl i => exact hs i | inr j => exact hd j
  have ne (g : GroupId) : first g ≠ second g := by cases g with | inl i => exact hws i | inr j => exact Ne.symm (hdm j)
  have inside (u : GroupId × Fin 2) : pin u ∈ joins G f u.1 := by unfold pin; split <;> first | apply one | apply two
  refine ⟨⟨f,pin,fits,pair,typ,nostar,apart,?_,?_,?_,fun j => hmrow _ j rfl,hgap,?_,?_⟩⟩
  · intro g; symm; apply eq_of_subset_of_card_le
    · simp only [pin,if_pos,one_ne_zero,if_false,insert_subset_iff,singleton_subset_iff]; exact ⟨one g,two g⟩
    · simp [pin,ne,count]
  · rintro ⟨g,u⟩ ⟨h,v⟩ he
    have gh : g = h := by
      by_contra hh; exact (Finset.disjoint_left.mp (apart g h hh)) (inside (g,u)) (he ▸ inside (h,v))
    subst h; exact Prod.ext rfl (index_inj (ne g) he)
  · intro p hp u he; obtain ⟨h₁,_⟩ := mem_common.mp (inside u); rw [←he] at h₁
    by_cases hh : leftPt u.1 = p
    · rw [hh] at h₁; exact G.irrefl h₁
    · exact (pair _ _ (group_points _).1 hp hh).2.1 h₁
  · intro i
    have hp := (test _ _ _ (show Role.free3 (.a i) (.x i) (.a ((i+1) : I)) from
      (by revert i; decide))).2.2.1
    have hwaste : waste G (f (.a i)) (w i) < t := lt_of_not_ge (fun hh => hp (mem_filter.mpr
      ⟨mem_univ _,w i,hw i,hh⟩))
    have hg : 2*t < (nbr G (w i) \ nbr G (s i)).card := by exact_mod_cast hδ.trans_lt (hgap i)
    let A := nbr G (w i) \ nbr G (s i)
    have h₁ := card_filter_add_card_filter_not (s := A) (fun y => ¬bad G (f (.a i)) y ∧ typical G y)
    have h₂ : A.filter (fun y => ¬(¬bad G (f (.a i)) y ∧ typical G y)) ⊆ (nbr G (w i)).filter (Eplus G (f (.a i))) := by
      intro y hy; obtain ⟨ha,hh⟩ := mem_filter.mp hy; apply mem_filter.mpr
      refine ⟨(mem_sdiff.mp ha).1,?_⟩; by_contra hn; exact hh ⟨fun hb => hn (Or.inl hb),by_contra fun hb => hn (Or.inr hb)⟩
    change t < (A.filter _).card; change 2*t < A.card at hg
    have h₃ := (card_le_card h₂).trans_lt hwaste; omega
  · intro i p hp hpa hpx W hW; exact (test _ _ _ (socket_free i p hp hpa hpx)).2.2.2.2 W hW

/-- Finite quantitative placement theorem. The first error test bounds the lost
root tuples; the second bounds discarded full scaffolds. All assumptions are
on graph statistics only (no assumed typical blocks or mixed tree marginals). -/
theorem placement_finite (G : SimpleGraph V) (δ : ℝ) {D t q L : ℕ} (h₀ : 0 < t)
    (ht : t^2 ≤ nv V) (hn : nv V ≤ D^2) (hD : D ≤ q*t) (hL : D^2 ≤ L*nv V)
    (hd : ∀ v, (nbr G v).card ≤ D) (hδ : (2*t : ℕ) ≤ δ*Real.sqrt (nv V))
    (hm : (2*t^2+2*D*t)*nv V ≤ loose G δ)
    (he : 6*(nv V)^5*((1+12*q^2)*defect G) ≤ t^14)
    (hbad : 8000*(2^20*D^18*defect G + 2^20*D^16*evilBudget (nv V) D L q (defect G)) < t^22) :
    Nonempty (Placement G δ t) := by
  have htD : t ≤ D := by nlinarith only [ht.trans hn]
  have lower := scaffold_lower G δ hd hD h₀ ht htD hm he
  have m := Nat.add_le_add_left (Nat.mul_le_mul_left (2^20*D^16) (evil_card G hd hD h₀ hL))
    (2^20*D^18*defect G)
  obtain ⟨f,hf,hg⟩ := transfer G D (h₀.trans_le htD) hn hd (scaffold G δ)
    (fun _ hf => (mem_filter.mp hf).2.1) (evil G t) ((Nat.mul_le_mul_left 8000 m).trans_lt (hbad.trans_le lower))
  exact assemble G δ t hδ f hf hg

end Erdos713.AliasLow
