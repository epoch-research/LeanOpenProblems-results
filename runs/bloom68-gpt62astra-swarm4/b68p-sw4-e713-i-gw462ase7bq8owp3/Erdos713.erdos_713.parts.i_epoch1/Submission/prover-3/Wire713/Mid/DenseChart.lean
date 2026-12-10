import Submission.Wire713.Mid.PlaneChart
import Submission.Wire713.Mid.LatinPerm
import Submission.Wire713.Mid.BoolClosure

/-!
# A dense partial Latin chart has order close to a power of two

After embedding each pencil into `Fin m`, complete each row to a permutation.
The completion is only used on the original filled cells when testing
properness and rectangle symmetry. The missing-cell budget lets us discard
sparse rows before applying the permutation and closure theorems.
-/

open Finset

namespace Mid713

private theorem pencil_embedding {V : Type*} (T : Finset V) {m : ℕ} (hT : T.card ≤ m) :
    Nonempty (T ↪ Fin m) :=
  Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe, Fintype.card_fin] using hT)

/-- In each padded row, the column and the symbol are two injective maps from
its cells into `Fin m`. Extend this correspondence to a permutation, keeping
track of the domain on which its values come from actual cells. -/
private theorem row_permutations {Q : Type*} [Fintype Q] {m : ℕ} (r c d : Q → Fin m)
    (hrc : ∀ ⦃p q⦄, r p = r q → c p = c q → p = q)
    (hrs : ∀ ⦃p q⦄, r p = r q → d p = d q → p = q) :
    ∃ (f : Fin m → Equiv.Perm (Fin m)) (S : Fin m → Finset (Fin m)),
      (∑ i, (S i).card) = Fintype.card Q ∧
      ∀ i b, b ∈ S i → ∃ p, r p = i ∧ c p = b ∧ d p = f i b := by
  classical
  let T (i : Fin m) := univ.filter fun p => r p = i
  let S (i : Fin m) := (T i).image c
  have row {i : Fin m} {p : Q} (hp : p ∈ T i) : r p = i := (mem_filter.mp hp).2
  have colInj (i : Fin m) : Set.InjOn c (T i) :=
    fun _ hp _ hq => hrc ((row hp).trans (row hq).symm)
  have extRow (i : Fin m) : ∃ e : Equiv.Perm (Fin m), ∀ p : T i, e (c p) = d p :=
    Equiv.Perm.exists_extending_pair (fun p : T i => c p) (fun p : T i => d p)
      (fun p q h => Subtype.ext (colInj i p.property q.property h))
      (fun p q h => Subtype.ext (hrs ((row p.property).trans (row q.property).symm) h))
  choose f hf using extRow
  refine ⟨f, S, ?_, ?_⟩
  · calc
      (∑ i, (S i).card) = ∑ i, (T i).card :=
        sum_congr rfl fun i _ => card_image_of_injOn (colInj i)
      _ = (univ : Finset Q).card :=
        (card_eq_sum_card_fiberwise (f := r) (fun _ _ => mem_univ _)).symm
      _ = Fintype.card Q := card_univ
  · intro i b hb
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hb
    exact ⟨p, row hp, rfl, (hf i ⟨p, hp⟩).symm⟩

/-- Discard every row with more than `m / 10^16` missing cells (tested
without rounding). There can be at most `m / 10^16` such rows. -/
private theorem trim_rows {m : ℕ} (hm : 0 < m) (S : Fin m → Finset (Fin m))
    (hp : (10^40 - 1) * m * m ≤ 10^40 * ∑ i, (S i).card) :
    ∃ I : Finset (Fin m), (∀ i ∈ I, 10^16 * (m - (S i).card) ≤ m) ∧
      (10^16 - 1) * m ≤ 10^16 * I.card := by
  classical
  let holes (i : Fin m) := m - (S i).card
  have partition (i : Fin m) : holes i + (S i).card = m :=
    Nat.sub_add_cancel (by simpa using card_le_univ (S i))
  have total : (∑ i, holes i) + (∑ i, (S i).card) = m * m := by
    rw [← sum_add_distrib]
    simp [partition]
  have budget : 10^40 * (∑ i, holes i) ≤ m * m := by
    rw [Nat.mul_assoc] at hp
    omega
  let I := univ.filter fun i => 10^16 * holes i ≤ m
  have heavy (i : Fin m) (hi : i ∈ Iᶜ) : m ≤ 10^16 * holes i :=
    le_of_lt (lt_of_not_ge fun h => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ i, h⟩))
  have charge : Iᶜ.card * m ≤ 10^16 * ∑ i, holes i := calc
    Iᶜ.card * m ≤ ∑ i ∈ Iᶜ, 10^16 * holes i := by
      simpa only [nsmul_eq_mul, Nat.cast_id] using Iᶜ.card_nsmul_le_sum _ m heavy
    _ ≤ ∑ i, 10^16 * holes i := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = _ := (mul_sum ..).symm
  have few : 10^16 * Iᶜ.card ≤ m := by
    apply Nat.le_of_mul_le_mul_right (c := m) _ hm
    calc
      10^16 * Iᶜ.card * m = 10^16 * (Iᶜ.card * m) := Nat.mul_assoc ..
      _ ≤ 10^16 * (10^16 * ∑ i, holes i) := Nat.mul_le_mul_left _ charge
      _ ≤ 10^40 * ∑ i, holes i := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ m * m := budget
  have parts : Iᶜ.card + I.card = m := by simp
  exact ⟨I, fun _ hi => (mem_filter.mp hi).2, by omega⟩

/-- In an `F`-free graph, a chart of density at least `1 - 10^(-40)` in a
padded `m × m` table forces `m` to be within a factor `5/4` of a power of two. -/
theorem power_near_of_dense_chart {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {l x y z : V} {R C D P : Finset V} (A : PlaneChart G l x y z R C D P)
    (hf : F.Free G) {m : ℕ} (hm : 0 < m) (hRm : R.card ≤ m) (hCm : C.card ≤ m)
    (hDm : D.card ≤ m) (hp : (10^40 - 1) * m * m ≤ 10^40 * P.card) :
    ∃ k : ℕ, 4 * m ≤ 5 * 2^k ∧ 4 * 2^k ≤ 5 * m := by
  classical
  obtain ⟨er⟩ := pencil_embedding R hRm
  obtain ⟨ec⟩ := pencil_embedding C hCm
  obtain ⟨ed⟩ := pencil_embedding D hDm
  let r (p : P) := er (A.row p)
  let c (p : P) := ec (A.col p)
  let d (p : P) := ed (A.sym p)
  obtain ⟨f, S, hcount, cell⟩ := row_permutations r c d
    (fun {_ _} hr hc => A.inj_rc (Prod.ext (er.injective hr) (ec.injective hc)))
    (fun {_ _} hr hd => A.inj_rs (Prod.ext (er.injective hr) (ed.injective hd)))
  obtain ⟨I, hmiss, hlo⟩ := trim_rows hm S (by rwa [hcount, Fintype.card_coe])
  have hhi : I.card ≤ m := (card_le_univ I).trans_eq (Fintype.card_fin m)

  have proper (i j : I) (b : Fin m) (hb : b ∈ S i ∩ S j) (he : f i b = f j b) : i = j := by
    obtain ⟨p, rp, cp, dp⟩ := cell _ _ (mem_inter.mp hb).1
    obtain ⟨q, rq, cq, dq⟩ := cell _ _ (mem_inter.mp hb).2
    have hpq : p = q := A.inj_cs (Prod.ext (ec.injective (cp.trans cq.symm))
      (ed.injective (dp.trans (he.trans dq.symm))))
    exact Subtype.ext (rp.symm.trans ((congrArg r hpq).trans rq))
  have rect (i j : I) (a b : Fin m) (ha : a ∈ S i ∩ S j) (hb : b ∈ S i ∩ S j)
      (he : f i a = f j b) : f i b = f j a := by
    obtain ⟨p00, r00, c00, d00⟩ := cell _ _ (mem_inter.mp ha).1
    obtain ⟨p01, r01, c01, d01⟩ := cell _ _ (mem_inter.mp hb).1
    obtain ⟨p10, r10, c10, d10⟩ := cell _ _ (mem_inter.mp ha).2
    obtain ⟨p11, r11, c11, d11⟩ := cell _ _ (mem_inter.mp hb).2
    have off := not_rect_any A hf (a := p00) (b := p01) (c := p10) (d := p11)
      (er.injective (r00.trans r01.symm)) (er.injective (r10.trans r11.symm))
      (ec.injective (c00.trans c10.symm)) (ec.injective (c01.trans c11.symm))
      (ed.injective (d00.trans (he.trans d11.symm)))
    exact d01.symm.trans ((congrArg ed off).trans d10)

  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨Q, Z, hQ, hid, hsub, hsize, hsep, hinv, hprod⟩ :=
    latinPerm_of_no_violating_rectangle (fun i : I => f i) (fun i : I => S i)
      (fun i => by simpa only [Fintype.card_fin] using hmiss i i.property)
      (by simp only [Fintype.card_fin, Fintype.card_coe]; exact ⟨hlo, by omega⟩) proper rect
  obtain ⟨k, h₁, h₂⟩ := power_two_of_almost_closed Q Z (by simpa only [Fintype.card_fin] using hm)
    (card_pos.mpr ⟨1, hsub hid⟩) hid hsub hsize hsep hinv hprod
  rw [Fintype.card_coe] at hQ
  exact ⟨k, by omega, by omega⟩

end Mid713
