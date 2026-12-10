import Submission.Count

/-! Fibre sizes for the *actual*, uncompressed gate. Disabled tests have centres too,
and each test has a port on each of the eight lines. -/
namespace E713.Quotient
open Finset Gate
set_option maxHeartbeats 1500000
open scoped Classical
noncomputable section

private theorem row_ne (p : Fin 7) : (row p).Nonempty := by revert p; decide

def home {k} : Test k → Fin 8
  | .inl (p,_) => (row p).min' (row_ne p)
  | .inr (p,i,_,_) => if i ∈ row p then i else (row p).min' (row_ne p)

theorem home_mem {k} (t : Test k) : home t ∈ row (role t) := by
  rcases t with ⟨p,b⟩|⟨p,i,j,b⟩
  · exact min'_mem ..
  · dsimp [home,role]; split <;> first | assumption | exact min'_mem ..

theorem support_sub {k} (t : Test k) : support t ⊆ row (role t) := by
  rcases t with a|⟨p,i,j,b⟩
  · exact Subset.rfl
  · dsimp [support,role]; split_ifs with h
    · simpa [insert_subset_iff,h.1,h.2.1]
    · simp

def placeS {k} : Gate.Small k → Fin 8
  | .inl (.inl l) => l
  | .inl (.inr t) => home t
  | .inr z => line z

def site {k} : Big k → Fin 7 ⊕ Fin 8
  | .inl (.inl l) => .inr l
  | .inl (.inr t) => .inl (role t)
  | .inr ⟨.inl l,_,_⟩ => .inr l
  | .inr ⟨.inr t,z,_⟩ => if line z.val = home t then .inr (home t) else .inl (role t)

def testsz (k : ℕ) := 7*mainCount k + 7*8*8*(62*k^4)

theorem card_test (k : ℕ) : Fintype.card (Test k) = testsz k := by
  simp [Test,testsz]; ring

private theorem fiber_bound {A S : Type*} [Fintype A] [Fintype S] (P : A → Prop) [DecidablePred P]
    (f : S → A) (hf : ∀ a, P a → ∃ s, f s = a) : Fintype.card {a // P a} ≤ Fintype.card S := by
  classical
  rw [Fintype.card_subtype]
  exact (card_le_card (t := univ.image f) (by simpa [Finset.subset_iff] using hf)).trans (card_image_le.trans_eq card_univ)

/-- One padding pool per line, not both pools; the two padding lines are distinct. -/
theorem small_load (k : ℕ) (l : Fin 8) : Fintype.card {a : Gate.Small k // placeS a = l} ≤
    1 + 2*testsz k + padding k := by
  let f : Unit ⊕ Test k ⊕ Test k ⊕ Fin (padding k) → Gate.Small k := Sum.elim (fun _ => .inl (.inl l))
    (Sum.elim (fun t => .inl (.inr t)) (Sum.elim (fun t => .inr (.inl (t,l)))
      (fun b => .inr (.inr (if l=6 then 0 else 1,b)))))
  refine (fiber_bound (fun a : Gate.Small k => placeS a = l) f ?_).trans ?_
  rotate_left
  · simp [testsz]; omega
  · rintro ((l'|t)|(⟨t,l'⟩|⟨i,b⟩)) he
    · change l' = l at he; subst l'; exact ⟨.inl (),rfl⟩
    · exact ⟨.inr (.inl t),rfl⟩
    · change l' = l at he; subst l'; exact ⟨.inr (.inr (.inl t)),rfl⟩
    · change padLine i = l at he; subst l
      refine ⟨.inr (.inr (.inr b)),?_⟩; fin_cases i <;> rfl

def pairs (p : Fin 7) := ((row p) ×ˢ (row p)).filter (fun q => q.1 < q.2)
private theorem npairs (p : Fin 7) : (pairs p).card = if p=5 then 6 else 3 := by revert p; decide

private def wit {k} (t : Test k) (l : Fin 8) (b : Fin (v k)) : Big k :=
  if hh : l ∈ support t then .inr ⟨.inr t, ⟨.inl (t,l), ⟨rfl,hh⟩⟩, b⟩ else .inl (.inr t)

private theorem pair_le (k : ℕ) (p : Fin 7) : pairCount k p ≤ 62*k^4 := by unfold pairCount; split <;> omega

/-- Each enabled pair uses just one batch of `v` point witnesses: its anchor is on
its first line. The coarse `testsz` term pays even for all inactive centres. -/
theorem point_load (k : ℕ) (p : Fin 7) : Fintype.card {b : Big k // site b = .inl p} ≤
    testsz k + mainCount k * 8 * v k + 186*k^4*v k := by
  let f : Test k ⊕ (Fin (mainCount k) × Fin 8 × Fin (v k)) ⊕
      (pairs p × Fin (pairCount k p) × Fin (v k)) → Big k := Sum.elim (fun t => .inl (.inr t))
    (Sum.elim (fun ⟨b,l,a⟩ => wit (.inl (p,b)) l a)
      (fun ⟨q,b,a⟩ => wit (.inr (p,q.val.1,q.val.2,b.castLE (pair_le k p))) q.val.2 a))
  refine (fiber_bound (fun b : Big k => site b = .inl p) f ?_).trans ?_
  rotate_left
  · simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]; rw [npairs]; simp only [testsz,pairCount]; split_ifs <;> ring_nf <;> rfl
  · rintro ((l|t)|⟨l|t,⟨z,hz⟩,a⟩) he
    · contradiction
    · exact ⟨.inl t,rfl⟩
    · contradiction
    rcases z with ⟨t',l⟩|z
    · obtain ⟨rfl,hl⟩ := hz
      change (if l = home t then Sum.inr (home t) else .inl (role t)) = .inl p at he
      split_ifs at he with hn
      obtain rfl := Sum.inl.inj he
      rcases t with ⟨q,b⟩|⟨q,i,j,b⟩
      · refine ⟨.inr (.inl (b,l,a)),?_⟩; change wit (.inl (q,b)) l a = _; unfold wit; exact dif_pos hl
      · change l ∈ (if i ∈ row q ∧ j ∈ row q ∧ i < j ∧ b.val < pairCount k q then {i,j} else ∅) at hl
        split_ifs at hl with hh
        · have hi : l ≠ i := by simpa [home,hh.1] using hn
          have hlj : l = j := by simpa [hi] using hl
          subst l
          let ij : pairs q := ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hh.1,hh.2.1⟩,hh.2.2.1⟩⟩
          refine ⟨.inr (.inr (ij,⟨b.val,hh.2.2.2⟩,a)),?_⟩
          change wit (.inr (q,i,j,b)) j a = _; unfold wit; exact dif_pos (by simp [support,hh])
        · simp at hl
    · contradiction

theorem cap_formula (k : ℕ) : cap k = 8 + 9*testsz k + 2*padding k + extra k := by
  simp [cap,s,Gate.Small,Gate.Flag,Port,testsz]; ring

/-- The padding witnesses alone imply a useful separation of the fibre and host degree
scales. This avoids assuming a separate lower bound on `n` in the final theorem. -/
theorem order_lower (k : ℕ) : padding k * u k ≤ h k := by
  let f (z : Fin (padding k) × Fin (u k)) : Vertex k := witness (.inl 6) (.inr (0,z.1)) rfl z.2
  have hi : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ hh
    dsimp only [f,witness] at hh
    have he := Sum.inr.inj (Sum.inr.inj hh)
    simp only [Sigma.mk.inj_iff,heq_eq_eq,true_and] at he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    have h3 := congrArg Subtype.val h1
    have h4 := congrArg Prod.snd (Sum.inr.inj h3)
    exact Prod.ext h4 h2
  simpa [h] using Fintype.card_le_of_injective f hi

/-- Uniform, deliberately coarse numerical guards. -/
theorem guards {k : ℕ} (hk : 1000 ≤ k) :
    100*(1+2*testsz k + padding k) ≤ 96*r k ∧
    100*(testsz k + mainCount k*8*v k + 186*k^4*v k) ≤ 96*r k ∧
    10*cap k ≤ 11*r k ∧ k*r k ≤ h k := by
  rw [cap_formula]; apply And.intro _ (And.intro _ (And.intro _ (le_trans _ (order_lower k))))
  all_goals simp only [testsz,padding,mainCount,mu,extra,r,v,u]; obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hk; ring_nf; omega

end
end E713.Quotient
