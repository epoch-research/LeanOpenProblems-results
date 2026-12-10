import Submission.CKHeavyLayout
import Submission.CKHeavyFan
import Submission.CKPortLabels
import Submission.CKOracleCore

/-! Assemble rich links and free tails into the anchored subdivision model. -/
namespace Erdos571.CK
open SimpleGraph Finset Fintype Function
open scoped Classical

universe u v

private theorem choose_layout {U : Type u} [Fintype U]
    (H : SimpleGraph U) (c : U → Bool) (s r B : ℕ) (hj : 2 ≤ s+1) :
    ∃ M : ℕ, 0 < M ∧ ∀ {V : Type v} [Fintype V] (G : SimpleGraph V) (z : V) (A Y : Finset V),
      card U + 1 ≤ A.card → (∀ a∈A, G.Adj z a) → Y.Nonempty →
      (∀ a∈A, (layer G a ((s+1)-1)).card ≤ B*Y.card) →
      (∀ a∈A, ∀ y∈Y, Oracle G (s+1) a y M) → Nonempty (AnchorModel H c (s+r) G) := by
  classical
  let E := OE H c
  let L := {u : U // c u = false}
  let R := {u : U // c u = true}
  let right : E → R := fun e => ⟨e.1.2, e.2.2.2⟩
  let D := 2 + card R + card E * r
  let Fan := Unit ⊕ (R ⊕ E × Fin r)
  let M := (B+1)*(D+(card L+2))+1 + ((card L+2)+card Fan + card E*(s+2))
  refine ⟨M, by dsimp [M]; omega, ?_⟩
  intro V inst G z A Y hA hz hy hsize hor
  have hL : card L ≤ card U := Fintype.card_subtype_le _
  obtain ⟨f,a,ha,_,hf⟩ := exists_left_labels L A (by omega)
  let F := portBlock z a f
  have hF : F.card ≤ card L+2 := card_portBlock_le z a f
  have hD : (B+1)*(D+F.card)+1 ≤ M := by
    have h := Nat.mul_le_mul_left (B+1) (Nat.add_le_add_left hF D)
    dsimp [M]; omega
  obtain ⟨Y', hY', W', _, hYn, hWn, hYF, hWF, hdegY, hdegW⟩ :=
    exists_oracle_core G a Y F (s+1) D B M hj hy (hsize a ha) hD (hor a ha)
  obtain ⟨fan⟩ := tailFan_exists G Y' W' right r hYn hWn hdegY hdegW
  let fr : Fan ↪ V := ⟨_,fan.inj⟩
  have hfr (i : Fan) : fr i ∉ F := by
    have h := mem_union.mp (fan.mem i)
    rcases h with h | h
    · exact disjoint_left.mp hYF h
    · exact disjoint_left.mp hWF h
  let blocked := F ∪ (univ.map fr)
  have hblocked : blocked.card + card E *(s+1+1) ≤ M := by
    have hk := card_union_le F (univ.map fr)
    simp only [card_map,card_univ] at hk
    show (F ∪ (univ.map fr)).card + card E * (s+2) ≤ _; dsimp only [M]; omega
  let start (e:E) : V := f ⟨e.1.1, e.2.2.1⟩
  let tip (e:E) : V := fan.path e (Fin.last r)
  obtain ⟨p, hp, hpavoid, hpair⟩ := choose_oracle_links G (s+1) M start tip blocked hblocked
    (fun e => hor _ (hf ⟨e.1.1,e.2.2.1⟩) _ (hY' (fan.last_mem e)))
  have hpp (e:E) : IsSeqPath G (p e) := mem_seqPaths.mp (mem_between.mp (hp e)).1
  let mid (ei : E × Fin s) : V := p ei.1 ei.2.castSucc.succ
  have hiMid (e : E) (i : Fin s) : mid (e,i) ∈ inner (p e) :=
    mem_inner.mpr ⟨i.castSucc.succ, by simp, by simp, rfl⟩
  have hmi : Injective mid := by
    rintro ⟨e,i⟩ ⟨e',i'⟩ he
    by_cases eq : e=e'
    · subst e'
      have he' := (hpp e).1 he
      have he'' := congrArg Fin.val he'
      exact Prod.ext rfl (Fin.ext (by simpa using he''))
    · exact False.elim (disjoint_left.mp (hpair eq) (hiMid e i) (he.symm ▸ hiMid e' i'))
  have hmb (ei : E × Fin s) : mid ei ∉ blocked :=
    disjoint_left.mp (hpavoid ei.1) (hiMid ei.1 ei.2)
  let fl : (Unit ⊕ L) → V := Sum.elim (fun _ : Unit => z) f
  have hlF (i : Unit ⊕ L) : fl i ∈ F := by
    cases i with
    | inl i => exact pivot_mem_portBlock ..
    | inr i => exact left_mem_portBlock ..
  have hfl : Injective fl := (injective_of_subsingleton (f := fun _ : Unit => z)).sumElim f.injective
    (fun _ i => (hz _ (hf i)).ne)
  let b : ((Unit ⊕ L) ⊕ (Fan ⊕ E × Fin s)) ↪ V :=
    ⟨Sum.elim fl (Sum.elim fr mid), hfl.sumElim (fr.injective.sumElim hmi
      (fun i ei he => hmb ei (mem_union_right _ (he ▸ mem_map_of_mem fr (mem_univ i)))))
      (fun i j he => by
        cases j with
        | inl j => change fl i = fr j at he; exact hfr j (he ▸ hlF i)
        | inr ei => change fl i = mid ei at he; exact hmb ei (mem_union_left _ (he ▸ hlF i)))⟩
  exact ⟨heavy_layout H c G s r b p fan.path
    (fun i => hz _ (hf i)) fan.adj (fun e => (mem_between.mp (hp e)).2.1)
    fan.zero (fun e => (mem_between.mp (hp e)).2.2) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun e => (hpp e).2) fan.step⟩

theorem force_of_grid {U : Type u} [Fintype U]
    (H : SimpleGraph U) (c : U → Bool) (l j B : ℕ) (hj : 2 ≤ j) (hjl : j ≤ l+1) :
    ∃ M : ℕ, 0 < M ∧ ∀ {V : Type v} [Fintype V] (G : SimpleGraph V) (z : V) (A Y : Finset V),
      card U + 1 ≤ A.card → (∀ a∈A, G.Adj z a) → Y.Nonempty →
      (∀ a∈A, (layer G a (j-1)).card ≤ B*Y.card) →
      (∀ a∈A, ∀ y∈Y, Oracle G j a y M) → Nonempty (AnchorModel H c l G) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  obtain ⟨r,rfl⟩ : ∃ r, l=s+r := ⟨l-s,by omega⟩
  exact choose_layout H c s r B hj

end Erdos571.CK
