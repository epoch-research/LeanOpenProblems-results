import Submission.RadixTransfer

/-! # Deterministic bound for representations with identical endpoint keys -/

namespace Erdos66.LoopBound
open Finset Radix
open Fin.NatCast

theorem slot_loop_cover {K p H R : ℕ} [NeZero p]
    (f : Fin K → Fin p → Fin p) (hf : ∀ t X Y, sliceRep f t t X Y ≤ (R:ℝ))
    (N : Fin (K*(p*(H*p)))) {c : ℕ} (hc : c ≤ 1) :
    ∃ S : Finset ℕ, S.card ≤ 8 * R ∧
    ∀ (t : Fin K) (x z : Fin p) (g : Fin H),
      pack t x g (f t x) + pack t z g (f t z) + c ≡ N.val [MOD K*(p*(H*p))] → pack t x g (f t x) ∈ S := by
  classical
  obtain ⟨⟨T,V⟩,rfl⟩ := (@Radix.push K (p*(H*p))).surjective N
  obtain ⟨⟨X,V⟩,rfl⟩ := (@Radix.push p (H*p)).surjective V
  obtain ⟨⟨J,Y⟩,rfl⟩ := (@Radix.push H p).surjective V
  have : NeZero K := T.neZero
  have : NeZero H := J.neZero
  let tag (i : Fin 2) : Fin K := ((T.val + K*i.val - c)/2 : ℕ)
  let guard (j k : Fin 2) : Fin H := ((J.val+H*k.val-j.val)/2 : ℕ)
  let roots (i k : Fin 2) := univ.filter (fun x : Fin p => f (tag i) x + f (tag i) ((X-i.val)-x) = Y-k.val)
  have hroots (i k : Fin 2) : (roots i k).card ≤ R := by
    have hh := hf (tag i) (X-i.val) (Y-k.val)
    simp only [sliceRep, sum_boole] at hh
    exact_mod_cast hh
  let V (a : Fin 2 × Fin 2 × Fin 2) := (roots a.1 a.2.2).image
    (fun x => pack (tag a.1) x (guard a.2.1 a.2.2) (f (tag a.1) x))
  refine ⟨univ.biUnion V,Finset.card_biUnion_le.trans ?_,?_⟩
  · exact (Finset.sum_le_sum (g := fun _ => R) fun a _ => Finset.card_image_le.trans (hroots a.1 a.2.2)).trans_eq (by simp)
  · intro t x z g h
    change _ ≡ pack T X J Y [MOD K*(p*(H*p))] at h
    obtain ⟨ht,hz,hg,hy⟩ := (pack_modEq_iff hc).mp h
    let i : Fin 2 := ⟨borrow T.val t.val c, by have := @borrow_le_one T.val t.val c; omega⟩
    let j : Fin 2 := ⟨borrow X.val x.val i.val, by have := @borrow_le_one X.val x.val i.val; omega⟩
    let k : Fin 2 := ⟨borrow J.val g.val j.val, by have := @borrow_le_one J.val g.val j.val; omega⟩
    have hi : tag i = t := by
      have h := mate_sum T t hc
      rw [← ht] at h
      change _ = _ + K*i.val at h
      dsimp only [tag]
      have hv : (T.val+K*i.val-c)/2 = t.val := by omega
      simp [hv]
    have hkey : guard j k = g := by
      have h := mate_sum J g (show j.val ≤ 1 by omega)
      rw [← hg] at h
      change _ = _ + H*k.val at h
      have hv : (J.val+H*k.val-j.val)/2=g.val := by omega
      simp [guard, hv]
    have hx : x ∈ roots i k := by
      rw [mate_mod] at hz
      exact mem_filter.mpr ⟨mem_univ _, by
        rw [hi, ← hz]
        exact eq_sub_of_add_eq hy⟩
    apply mem_biUnion.mpr ⟨(i,j,k),mem_univ _,?_⟩
    apply mem_image.mpr ⟨x,hx,?_⟩
    simp [hi,hkey]

theorem digit_congruence {n a b Q v : ℕ} (h : a+b=n) (hQ : 0<Q) :
    ∃ c : ℕ, c ≤ 1 ∧ a/Q%v+b/Q%v+c ≡ n/Q%v [MOD v] := by
  let c := if Q ≤ a % Q + b % Q then 1 else 0
  refine ⟨c, by dsimp only [c]; split <;> decide, ?_⟩
  have he := Nat.add_div (a := a) (b := b) hQ
  change _ = _ + c at he
  rw [h] at he
  rw [he]
  apply Nat.ModEq.trans _ (Nat.mod_modEq _ _).symm
  exact ((Nat.mod_modEq _ _).add (Nat.mod_modEq _ _)).add_right _

theorem epoch_loop_bound {B Q : ℕ → ℕ} (hQ : ∀ i, 0 < Q i)
    (hQstep : ∀ i, Q (i+1) = Q i * B i) (hl : ℕ) (d M n : ℕ) (S : Finset ℕ)
    (hSn : ∀ a ∈ S, a ≤ n)
    (hprefix : ∀ a ∈ S, a % (Q hl) = (n-a) % (Q hl))
    (hsuffix : ∀ a ∈ S, a / (Q (hl+d)) = (n-a) / (Q (hl+d)))
    (slotCover : ∀ i : Fin d, ∀ c : Fin 2, ∃ V : Finset ℕ, V.card ≤ M ∧
      ∀ a ∈ S, let q := Q (hl+i.val); let v := B (hl+i.val)
        a/q%v + (n-a)/q%v + c.val ≡ n/q%v [MOD v] → a/q%v ∈ V) :
    S.card ≤ 2*(2*M)^d := by
  classical
  let P := Q hl
  let Vpre := ({(n%P)/2, (n%P+P)/2} : Finset ℕ)
  have hpre (a : ℕ) (ha : a ∈ S) : a%P ∈ Vpre := by
    have hsum : a + (n-a) = n := by have := hSn a ha; omega
    have hp := hprefix a ha
    change a % P = (n-a)%P at hp
    have hmod := Nat.add_mod a (n-a) P
    rw [hsum, ← hp] at hmod
    have hlt := Nat.mod_lt a (hQ hl)
    change a%P < P at hlt
    by_cases hy : a%P+a%P < P
    · rw [Nat.mod_eq_of_lt hy] at hmod
      simp only [Vpre, mem_insert, mem_singleton]; left; omega
    · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt hy), Nat.mod_eq_of_lt (show a%P+a%P-P<P by omega)] at hmod
      simp only [Vpre, mem_insert, mem_singleton]; right; omega
  choose V hV using slotCover
  let R (i : Fin d) := univ.biUnion (V i)
  have hR (i : Fin d) : (R i).card ≤ 2*M :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum (g:=fun _=>M) (fun c _ => (hV i c).1)).trans_eq (by simp))
  let dig (a : ℕ) (i : Fin d) := a/Q (hl+i.val)%B (hl+i.val)
  let code (a : ℕ) := (a%P, dig a)
  have hf : Set.MapsTo code S ((Vpre ×ˢ Fintype.piFinset R : Finset _) : Set _) := by
    intro a ha
    apply Finset.mem_product.mpr ⟨hpre a ha, Fintype.mem_piFinset.mpr ?_⟩
    intro i
    obtain ⟨c,hc,hcon⟩ := @digit_congruence n a (n-a) _ (B (hl+i.val)) (by have := hSn a ha; omega) (hQ (hl+i.val))
    exact mem_biUnion.mpr ⟨⟨c,by omega⟩, mem_univ _, (hV i ⟨c,by omega⟩).2 a ha hcon⟩
  have hsuf (a : ℕ) (ha : a ∈ S) : a/Q (hl+d) = n/Q (hl+d)/2 := by
    have hsum : a + (n-a)=n := by have := hSn a ha; omega
    have hh := Nat.add_div (a:=a) (b:=n-a) (hQ (hl+d))
    rw [hsum, ← hsuffix a ha] at hh
    split at hh <;> omega
  have hi : Set.InjOn code S := by
    intro a ha b hb he
    have hpre := congrArg Prod.fst he
    have hdig (i : Fin d) := congrFun (congrArg Prod.snd he) i
    have hstep (j : ℕ) (hj : j ≤ d) : a % Q (hl+j) = b % Q (hl+j) := by
      induction j with
      | zero => exact hpre
      | succ j ih =>
        rw [← Nat.add_assoc, hQstep, Nat.mod_mul, Nat.mod_mul, ih (by omega)]
        congr 1
        exact congrArg (Q (hl+j) * ·) (hdig ⟨j,by omega⟩)
    have hhigh : a / Q (hl+d) = b / Q (hl+d) := (hsuf a ha).trans (hsuf b hb).symm
    calc
      a = _ := (Nat.mod_add_div a (Q (hl+d))).symm
      _ = _ := congrArg₂ (fun r q => r+Q (hl+d)*q) (hstep d le_rfl) hhigh
      _ = b := Nat.mod_add_div ..
  refine (Finset.card_le_card_of_injOn code hf hi).trans ?_
  rw [Finset.card_product, Fintype.card_piFinset]
  refine Nat.mul_le_mul ?_ ?_
  · exact Finset.card_le_two
  · simpa using Finset.prod_le_prod' (s := univ) (fun (i : Fin d) _ => hR i)

end Erdos66.LoopBound
