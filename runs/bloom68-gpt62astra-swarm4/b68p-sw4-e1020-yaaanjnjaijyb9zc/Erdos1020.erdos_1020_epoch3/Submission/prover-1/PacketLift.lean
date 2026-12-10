import Submission.PacketBasic
import Submission.MaxPair
import Submission.LayerReduction

/-!
# Lifting a shifted pair to packet rows

The old vertices are `Fin m`, whereas the certificate labels them `1,…,m` and adds
one final vertex `m+1`. A row containing the final vertex projects to a triple; every
other row projects to a quadruple. The upper-shadow condition accounts for precisely
the change of rank when a row is moved down in the coordinatewise order.
-/

namespace Erdos1020.Packets
open Finset Shifts LayerReduction
open scoped FinsetFamily

namespace Lift

variable {m r : ℕ}

/-- The underlying finite edge of an increasing list of vertices. -/
private def edge (f : Fin r ↪o Fin m) : Finset (Fin m) := univ.map f.toEmbedding

@[simp] private lemma card_edge (f : Fin r ↪o Fin m) : (edge f).card = r := by
  simp [edge]

private lemma mem_edge {f : Fin r ↪o Fin m} {x : Fin m} : x ∈ edge f ↔ ∃ i, f i = x := by
  simp [edge]

@[simp] private lemma edge_sorted (e : Finset (Fin m)) (h : e.card = r) :
    edge (e.orderEmbOfFin h) = e := e.map_orderEmbOfFin_univ h

private lemma edge_injective : Function.Injective (edge (r := r) (m := m)) := by
  intro f g h
  have cf := card_edge g
  calc f = (edge g).orderEmbOfFin cf := orderEmbOfFin_unique' _ fun i ↦ h ▸ mem_edge.mpr ⟨i, rfl⟩
       _ = g := (orderEmbOfFin_unique' cf fun i ↦ mem_edge.mpr ⟨i, rfl⟩).symm

/-- Ordered quadruple of old vertices, with one-based labels. -/
def longRow (f : Fin 4 ↪o Fin m) : Q :=
  ⟨(f 0).val + 1, (f 1).val + 1, (f 2).val + 1, (f 3).val + 1⟩

/-- Ordered triple of old vertices, completed by the new last vertex. -/
def shortRow (f : Fin 3 ↪o Fin m) : Q :=
  ⟨(f 0).val + 1, (f 1).val + 1, (f 2).val + 1, m + 1⟩

private lemma valid_long (f : Fin 4 ↪o Fin m) : Q.Valid m (longRow f) :=
  ⟨Nat.succ_pos _, Nat.succ_lt_succ (f.strictMono (by decide : (0 : Fin 4) < 1)),
    Nat.succ_lt_succ (f.strictMono (by decide : (1 : Fin 4) < 2)),
    Nat.succ_lt_succ (f.strictMono (by decide : (2 : Fin 4) < 3)), (f 3).isLt⟩

private lemma valid_short (f : Fin 3 ↪o Fin m) : Q.Valid (m + 1) (shortRow f) :=
  ⟨Nat.succ_pos _, Nat.succ_lt_succ (f.strictMono (by decide : (0 : Fin 3) < 1)),
    Nat.succ_lt_succ (f.strictMono (by decide : (1 : Fin 3) < 2)),
    Nat.succ_lt_succ (f 2).isLt, le_rfl⟩

private lemma exists_long {q : Q} (h : Q.Valid m q) : ∃ f : Fin 4 ↪o Fin m, longRow f = q := by
  obtain ⟨a,b,c,d⟩ := q
  change 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ d ≤ m at h
  obtain ⟨ha,hab,hbc,hcd,hd⟩ := h
  let f : Fin 4 → Fin m := ![⟨a-1, by omega⟩, ⟨b-1, by omega⟩, ⟨c-1, by omega⟩, ⟨d-1, by omega⟩]
  have hf : StrictMono f := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i; fin_cases i <;> change _ - 1 < _ - 1 <;> omega
  refine ⟨.ofStrictMono f hf, ?_⟩
  change Q.mk ((a-1)+1) ((b-1)+1) ((c-1)+1) ((d-1)+1) = ⟨a,b,c,d⟩
  congr 1 <;> omega

private lemma exists_short {q : Q} (h : Q.Valid (m+1) q) (hlast : q.d = m+1) :
    ∃ f : Fin 3 ↪o Fin m, shortRow f = q := by
  obtain ⟨a,b,c,d⟩ := q
  change d = m+1 at hlast
  subst d
  change 0 < a ∧ a < b ∧ b < c ∧ c < m+1 ∧ m+1 ≤ m+1 at h
  obtain ⟨ha,hab,hbc,hc,-⟩ := h
  let f : Fin 3 → Fin m := ![⟨a-1, by omega⟩, ⟨b-1, by omega⟩, ⟨c-1, by omega⟩]
  have hf : StrictMono f := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i; fin_cases i <;> change _ - 1 < _ - 1 <;> omega
  refine ⟨.ofStrictMono f hf, ?_⟩
  change Q.mk ((a-1)+1) ((b-1)+1) ((c-1)+1) (m+1) = ⟨a,b,c,m+1⟩
  congr 1 <;> omega

private lemma row_cases {q : Q} (h : Q.Valid (m+1) q) :
    (∃ f : Fin 3 ↪o Fin m, shortRow f = q) ∨ (∃ f : Fin 4 ↪o Fin m, longRow f = q) := by
  by_cases hd : q.d = m+1
  · exact Or.inl (exists_short h hd)
  · obtain ⟨ha,hab,hbc,hcd,hb⟩ := h
    exact Or.inr (exists_long ⟨ha,hab,hbc,hcd,by omega⟩)

private def vertices (q : Q) := [q.a, q.b, q.c, q.d]

/-- Project the certificate row to the old vertices. For `q.Valid (m+1)`, this
removes only the final vertex, if present, and converts to zero-based ordinals. -/
def project (m : ℕ) (q : Q) : Finset (Fin m) :=
  univ.filter (fun x : Fin m ↦ x.val + 1 ∈ vertices q)

private lemma mem_project {q : Q} {x : Fin m} : x ∈ project m q ↔ x.val + 1 ∈ vertices q :=
  mem_filter_univ _

@[simp] private lemma project_long (f : Fin 4 ↪o Fin m) : project m (longRow f) = edge f := by
  ext x
  simp only [mem_project, vertices, longRow, List.mem_cons, List.not_mem_nil, or_false,
    Nat.add_left_inj, mem_edge]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨0, Fin.ext h.symm⟩
    · exact ⟨1, Fin.ext h.symm⟩
    · exact ⟨2, Fin.ext h.symm⟩
    · exact ⟨3, Fin.ext h.symm⟩
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp

@[simp] private lemma project_short (f : Fin 3 ↪o Fin m) : project m (shortRow f) = edge f := by
  ext x
  simp only [mem_project, vertices, shortRow, List.mem_cons, List.not_mem_nil, or_false,
    Nat.add_left_inj, mem_edge, ne_of_lt x.isLt]
  constructor
  · rintro (h | h | h)
    · exact ⟨0, Fin.ext h.symm⟩
    · exact ⟨1, Fin.ext h.symm⟩
    · exact ⟨2, Fin.ext h.symm⟩
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp

/-- Valid packet rows on `[n]` correspond bijectively to four-subsets of `Fin n`.
The forward map is `project`; its inverse sorts in ordinal order and adds one. -/
noncomputable def rowEquiv (n : ℕ) : {q : Q // Q.Valid n q} ≃ {e : Finset (Fin n) // e.card = 4} where
  toFun q := ⟨project n q, by obtain ⟨f, hf⟩ := exists_long q.2; simp [← hf]⟩
  invFun e := ⟨longRow (e.1.orderEmbOfFin e.2), valid_long _⟩
  left_inv q := by
    obtain ⟨f, hf⟩ := exists_long q.2
    apply Subtype.ext
    change longRow ((project n q.val).orderEmbOfFin _) = q.val
    refine (congrArg longRow (orderEmbOfFin_unique' _ (f := f) ?_).symm).trans hf
    intro i; rw [← hf, project_long]; exact mem_edge.mpr ⟨i, rfl⟩
  right_inv e := by apply Subtype.ext; exact (project_long _).trans (edge_sorted e.1 e.2)

private def picked (A R : Finset (Finset (Fin m))) (q : Q) : Prop :=
  if q.d = m+1 then project m q ∈ A else project m q ∈ R

private lemma long_ne_last (f : Fin 4 ↪o Fin m) : (longRow f).d ≠ m+1 :=
  fun h ↦ (f 3).isLt.ne (Nat.add_right_cancel h)

@[simp] private lemma picked_short {A R : Finset (Finset (Fin m))} (f : Fin 3 ↪o Fin m) :
    picked A R (shortRow f) ↔ edge f ∈ A := by
  simp [picked, show (shortRow f).d = m+1 from rfl]

@[simp] private lemma picked_long {A R : Finset (Finset (Fin m))} (f : Fin 4 ↪o Fin m) :
    picked A R (longRow f) ↔ edge f ∈ R := by simp [picked, long_ne_last]

/-- A coordinatewise lowering of increasing ordinal coordinates preserves membership
in a shifted family: extend the matched coordinates to a permutation of the ground set. -/
private lemma lower_edge {F : Finset (Finset (Fin m))} (hF : LeftShifted F)
    {f g : Fin r ↪o Fin m} (hle : ∀ i, f i ≤ g i) (hg : edge g ∈ F) : edge f ∈ F := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair g f g.injective f.injective
  have hm : (edge g).map σ.toEmbedding = edge f := by
    unfold edge; rw [map_map]
    congr 1; exact Function.Embedding.ext (fun i ↦ hσ i)
  rw [← hm]
  apply hF.map_mem _ hg
  intro x hx; obtain ⟨i,rfl⟩ := mem_edge.mp hx
  rw [hσ]; exact hle i

private lemma three_le {f g : Fin 3 ↪o Fin m}
    (h₀ : (f 0).val + 1 ≤ (g 0).val + 1) (h₁ : (f 1).val + 1 ≤ (g 1).val + 1)
    (h₂ : (f 2).val + 1 ≤ (g 2).val + 1) : ∀ i, f i ≤ g i := by
  intro i; fin_cases i
  · exact Nat.le_of_succ_le_succ h₀
  · exact Nat.le_of_succ_le_succ h₁
  · exact Nat.le_of_succ_le_succ h₂

/-- The lifted selection is a Gale downset. In the mixed case lower the old triple
first, then extend by the fourth vertex using the shadow hypothesis. -/
private lemma picked_down {A R : Finset (Finset (Fin m))} (hA : LeftShifted A)
    (hR : LeftShifted R) (hup : ∂⁺ A ⊆ R) {p q : Q} (hp : Q.Valid (m+1) p)
    (hq : Q.Valid (m+1) q) (h : p ≤ q) : picked A R q → picked A R p := by
  rcases row_cases hp with ⟨f,rfl⟩ | ⟨f,rfl⟩ <;> rcases row_cases hq with ⟨g,rfl⟩ | ⟨g,rfl⟩
  · simp only [picked_short]
    exact lower_edge hA (three_le h.1 h.2.1 h.2.2.1)
  · have hh : m+1 ≤ (g 3).val + 1 := h.2.2.2
    have := (g 3).isLt
    omega
  · simp only [picked_short, picked_long]
    intro hg
    let f' : Fin 3 ↪o Fin m := Fin.castSuccOrderEmb.trans f
    have hf' : edge f' ∈ A := lower_edge hA (three_le h.1 h.2.1 h.2.2.1) hg
    apply hup (mem_upShadow_iff_exists_mem_card_add_one.mpr ⟨edge f', hf', ?_, by simp⟩)
    intro x hx; obtain ⟨i,rfl⟩ := mem_edge.mp hx
    exact mem_edge.mpr ⟨i.castSucc, rfl⟩
  · simp only [picked_long]
    apply lower_edge hR
    intro i; fin_cases i
    · exact Nat.le_of_succ_le_succ h.1
    · exact Nat.le_of_succ_le_succ h.2.1
    · exact Nat.le_of_succ_le_succ h.2.2.1
    · exact Nat.le_of_succ_le_succ h.2.2.2

/-- The certificate charges unselected rows. -/
private noncomputable def missing (A R : Finset (Finset (Fin m))) (q : Q) : ℤ := by
  classical
  exact if picked A R q then 0 else 1

private lemma missing_binary (A R : Finset (Finset (Fin m))) (q : Q) :
    missing A R q = 0 ∨ missing A R q = 1 := by
  classical
  by_cases h : picked A R q <;> simp [missing, h]

private lemma missing_mono {A R : Finset (Finset (Fin m))} (hA : LeftShifted A)
    (hR : LeftShifted R) (hup : ∂⁺ A ⊆ R) {p q : Q} (hp : Q.Valid (m+1) p)
    (hq : Q.Valid (m+1) q) (hle : p ≤ q) : missing A R p ≤ missing A R q := by
  classical
  by_cases h : picked A R q
  · simp [missing, h, picked_down hA hR hup hp hq hle h]
  · unfold missing; split_ifs <;> omega

private lemma project_nonempty {q : Q} (hv : Q.Valid (m+1) q) : (project m q).Nonempty := by
  rcases row_cases hv with ⟨f,rfl⟩ | ⟨f,rfl⟩ <;> simp only [project_short, project_long] <;>
    exact ⟨f 0, mem_edge.mpr ⟨0, rfl⟩⟩

/-- If every row of a vertex-disjoint list is selected, its projections are a matching
in the old pair. Nonemptiness matters: it makes the projections distinct. -/
private lemma covers {k : ℕ} {A R : Finset (Finset (Fin m))} (hno : ¬ HasMatching (A ∪ R) k)
    (rows : List Q) (hlen : rows.length = k) (hv : ∀ q ∈ rows, Q.Valid (m+1) q)
    (hd : (rows.flatMap vertices).Nodup) : ∃ q ∈ rows, missing A R q = 1 := by
  classical
  by_contra! h
  apply hno
  let l := rows.map (project m)
  have hdis : l.Pairwise Disjoint := List.pairwise_map.mpr ((List.nodup_flatMap.mp hd).2.imp
    fun hh ↦ Finset.disjoint_left.mpr fun _ hx hy ↦ hh (mem_project.mp hx) (mem_project.mp hy))
  have hnd : l.Nodup := hdis.imp_of_mem fun hx _ hh heq ↦ by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    obtain ⟨x,hx⟩ := project_nonempty (hv q hq)
    exact Finset.disjoint_left.mp hh hx (heq ▸ hx)
  refine ⟨l.toFinset, ?_, by rw [List.toFinset_card_of_nodup hnd]; simpa [l] using hlen, ?_⟩
  · intro e he; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    have hq' : picked A R q := by
      by_contra hn
      exact h q hq (by simp [missing, hn])
    unfold picked at hq'
    split at hq' <;> simp [hq']
  · intro x hx y hy hxy
    exact hdis.forall (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) hxy

private lemma valid_weaken {n : ℕ} {q : Q} (hmn : m ≤ n) (h : Q.Valid m q) : Q.Valid n q :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans hmn⟩

/-- Sum on a stratum of valid rows by projecting bijectively onto an old uniform layer. -/
private lemma sum_project {S : Finset Q} {φ : Q → ℤ} {ψ : Finset (Fin m) → ℤ}
    (encode : (Fin r ↪o Fin m) → Q) (hs : ∀ q, q ∈ S ↔ ∃ f, encode f = q)
    (hproj : ∀ f, project m (encode f) = edge f) (hval : ∀ f, φ (encode f) = ψ (edge f)) :
    ∑ q ∈ S, φ q = ∑ e ∈ (univ : Finset (Fin m)).powersetCard r, ψ e := by
  apply sum_bij (fun q _ ↦ project m q)
  · intro q hq; obtain ⟨f,rfl⟩ := (hs q).mp hq
    rw [mem_powersetCard_univ, hproj, card_edge]
  · intro q hq q' hq' h
    obtain ⟨f,rfl⟩ := (hs q).mp hq; obtain ⟨g,rfl⟩ := (hs q').mp hq'
    rw [hproj, hproj] at h; exact congrArg encode (edge_injective h)
  · intro e he
    let f := e.orderEmbOfFin (mem_powersetCard_univ.mp he)
    exact ⟨encode f, (hs _).mpr ⟨f,rfl⟩, (hproj f).trans (edge_sorted e _)⟩
  · intro q hq; obtain ⟨f,rfl⟩ := (hs q).mp hq; rw [hproj]; exact hval f

private lemma layer_subset {F : Finset (Finset (Fin m))} (hu : (F : Set (Finset (Fin m))).Sized r) :
    F ⊆ univ.powersetCard r := fun _ he ↦ mem_powersetCard_univ.mpr (hu he)

private lemma sum_missing_layer {F : Finset (Finset (Fin m))}
    (hu : (F : Set (Finset (Fin m))).Sized r) (w : ℕ) :
    ∑ e ∈ (univ : Finset (Fin m)).powersetCard r, (w : ℤ) * (if e ∈ F then 0 else 1) =
      (w : ℤ) * ((m.choose r - F.card : ℕ) : ℤ) := by
  classical
  simp only [mul_ite, mul_zero, mul_one, sum_ite, sum_const_zero, zero_add, sum_const,
    nsmul_eq_mul, filter_notMem_eq_sdiff, card_sdiff_of_subset (layer_subset hu), card_powersetCard,
    card_univ, Fintype.card_fin, mul_comm]

/-- The final-vertex stratum counts missing triples and its complement counts missing quads. -/
private lemma weighted_count {w₁ w₂ : ℕ} {A R : Finset (Finset (Fin m))}
    (huA : (A : Set (Finset (Fin m))).Sized 3) (huR : (R : Set (Finset (Fin m))).Sized 4) :
    ∑ q ∈ allQ (m+1), weight (m+1) w₁ w₂ q * missing A R q =
      (w₂ : ℤ) * ((m.choose 3 - A.card : ℕ) : ℤ) + (w₁ : ℤ) * ((m.choose 4 - R.card : ℕ) : ℤ) := by
  classical
  rw [← sum_filter_add_sum_filter_not (allQ (m+1)) (fun q ↦ q.d = m+1)]
  apply congrArg₂ (· + ·)
  · refine (sum_project shortRow ?_ project_short ?_).trans (sum_missing_layer huA w₂)
    · intro q; rw [mem_filter, mem_allQ]
      exact ⟨fun ⟨hv,hl⟩ ↦ exists_short hv hl, fun ⟨f,hf⟩ ↦ hf ▸ ⟨valid_short f, rfl⟩⟩
    · intro f; simp [weight, missing, show (shortRow f).d = m+1 from rfl]
  · refine (sum_project longRow ?_ project_long ?_).trans (sum_missing_layer huR w₁)
    · intro q; rw [mem_filter, mem_allQ]
      refine ⟨fun ⟨hv,hl⟩ ↦ ?_, fun ⟨f,hf⟩ ↦ hf ▸ ⟨valid_weaken (Nat.le_succ m) (valid_long f), long_ne_last f⟩⟩
      obtain ⟨ha,hab,hbc,hcd,hd⟩ := hv
      exact exists_long ⟨ha,hab,hbc,hcd,by omega⟩
    · intro f; simp [weight, missing, long_ne_last]

/-- If the least completed triple is missing, no triple was selected. -/
private lemma empty_endpoint {A R : Finset (Finset (Fin m))} (hm : 3 ≤ m)
    (huA : (A : Set (Finset (Fin m))).Sized 3) (hA : LeftShifted A) (hR : LeftShifted R)
    (hup : ∂⁺ A ⊆ R) (hmiss : ¬ picked A R ⟨1,2,3,m+1⟩) : A = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  let f := e.orderEmbOfFin (huA he)
  have hv := valid_short f
  have hv₀ : Q.Valid (m+1) ⟨1,2,3,m+1⟩ := by unfold Q.Valid; dsimp; omega
  have hle : (⟨1,2,3,m+1⟩ : Q) ≤ shortRow f := by
    obtain ⟨ha,hab,hbc,-,-⟩ := hv
    change 1 ≤ (shortRow f).a ∧ 2 ≤ (shortRow f).b ∧ 3 ≤ (shortRow f).c ∧ m+1 ≤ m+1
    omega
  exact hmiss (picked_down hA hR hup hv₀ hv hle ((picked_short f).mpr (by simpa [f] using he)))

private lemma card_le_star {F : Finset (Finset (Fin m))} (t : Fin m)
    (hu : (F : Set (Finset (Fin m))).Sized r) (hne : ∀ e ∈ F, ¬ e ⊆ Ici t) :
    F.card ≤ m.choose r - (m - t.val).choose r := by
  have sub : F ⊆ univ.powersetCard r \ (Ici t).powersetCard r := fun e he ↦ mem_sdiff.mpr
    ⟨layer_subset hu he, fun h ↦ hne e he (mem_powersetCard.mp h).1⟩
  simpa only [card_sdiff_of_subset (powersetCard_mono (subset_univ (Ici t))), card_powersetCard,
    card_univ, Fintype.card_fin, Fin.card_Ici] using card_le_card sub

/-- If the least four-set starting at `k` is missing, every selected old edge meets
one of the first `k-1` old vertices. Counting the two layers of that star is sharp. -/
private lemma star_endpoint {k : ℕ} {A R : Finset (Finset (Fin m))} (hk : 2 ≤ k) (hm : k+3 ≤ m+1)
    (huA : (A : Set (Finset (Fin m))).Sized 3) (huR : (R : Set (Finset (Fin m))).Sized 4)
    (hA : LeftShifted A) (hR : LeftShifted R) (hup : ∂⁺ A ⊆ R)
    (hmiss : ¬ picked A R ⟨k,k+1,k+2,k+3⟩) :
    (m - (k-1)).choose 4 * A.card ≤ (m.choose 4 - R.card) * (m.choose 3 - (m - (k-1)).choose 3) := by
  have hv₀ : Q.Valid (m+1) ⟨k,k+1,k+2,k+3⟩ := by unfold Q.Valid; dsimp; omega
  have early {q : Q} (hv : Q.Valid (m+1) q) (hp : picked A R q) : q.a < k := by
    by_contra! h
    apply hmiss (picked_down hA hR hup hv₀ hv ?_ hp)
    obtain ⟨_, hab,hbc,hcd,_⟩ := hv
    change k ≤ q.a ∧ k+1 ≤ q.b ∧ k+2 ≤ q.c ∧ k+3 ≤ q.d
    omega
  let t : Fin m := ⟨k-1, by omega⟩
  have cap {d : ℕ} {F : Finset (Finset (Fin m))} (hu : (F : Set (Finset (Fin m))).Sized d)
      (i : Fin d) (encode : (Fin d ↪o Fin m) → Q) (hc : ∀ f, Q.Valid (m+1) (encode f) ∧
        (encode f).a = (f i).val+1 ∧ (edge f ∈ F → picked A R (encode f))) :
      F.card ≤ m.choose d - (m - (k-1)).choose d := by
    apply card_le_star t hu
    intro e he hsub
    let f := e.orderEmbOfFin (hu he)
    have hle : t ≤ f i := mem_Ici.mp (hsub (e.orderEmbOfFin_mem (hu he) i))
    change k-1 ≤ (f i).val at hle
    have hlt := early (hc f).1 ((hc f).2.2 (by simpa [f] using he))
    rw [(hc f).2.1] at hlt
    omega
  have ha := cap huA 0 shortRow (fun f ↦ ⟨valid_short f, rfl, (picked_short f).mpr⟩)
  have hr := cap huR 0 longRow (fun f ↦ ⟨valid_weaken (Nat.le_succ m) (valid_long f), rfl, (picked_long f).mpr⟩)
  have := Nat.choose_le_choose 4 (Nat.sub_le m (k-1))
  exact Nat.mul_le_mul (by omega) ha

/-- Cancel the positive certificate scale without division or rational arithmetic. -/
private lemma unweight {w₁ w₂ u a z B C : ℕ} (hw₂ : 0 < w₂) (ha : a ≤ u)
    (hbal : w₁ * C = w₂ * B)
    (h : (w₂ : ℤ) * u ≤ (w₂ : ℤ) * ((u - a : ℕ) : ℤ) + (w₁ : ℤ) * z) : C * a ≤ z * B := by
  rw [Nat.cast_sub ha] at h
  have h' : w₂ * a ≤ w₁ * z := by
    exact_mod_cast (show (w₂ : ℤ) * (a : ℤ) ≤ (w₁ : ℤ) * (z : ℤ) by linarith)
  apply Nat.le_of_mul_le_mul_left (c := w₂) _ hw₂
  calc w₂ * (C * a) = C * (w₂ * a) := by ac_rfl
       _ ≤ C * (w₁ * z) := Nat.mul_le_mul_left _ h'
       _ = (w₁ * C) * z := by ac_rfl
       _ = _ := by rw [hbal]; ac_rfl

private lemma shifted_bound {k w₁ w₂ : ℕ} {A R : Finset (Finset (Fin m))}
    (hk : 2 ≤ k) (hm : m+1 = 4*k) (hw₂ : 0 < w₂)
    (hbal : w₁ * (m - (k-1)).choose 4 = w₂ * (m.choose 3 - (m - (k-1)).choose 3))
    (hglobal : GlobalBound k w₁ w₂)
    (huA : (A : Set (Finset (Fin m))).Sized 3) (huR : (R : Set (Finset (Fin m))).Sized 4)
    (hA : LeftShifted A) (hR : LeftShifted R) (hup : ∂⁺ A ⊆ R) (hno : ¬ HasMatching (A ∪ R) k) :
    (m - (k-1)).choose 4 * A.card ≤ (m.choose 4 - R.card) * (m.choose 3 - (m - (k-1)).choose 3) := by
  classical
  by_cases hs : picked A R ⟨k,k+1,k+2,k+3⟩
  · by_cases hc : picked A R ⟨1,2,3,m+1⟩
    · have hg := hglobal (missing A R)
      rw [← hm] at hg
      have h := hg (fun q _ ↦ missing_binary A R q) (fun _ _ ↦ missing_mono hA hR hup)
        (covers hno) (by simp [missing, hs]) (by simp [missing, hc])
      rw [weighted_count huA huR] at h
      have hca : A.card ≤ m.choose 3 := by
        simpa [card_powersetCard] using card_le_card (layer_subset huA)
      exact unweight hw₂ hca hbal (by simpa using h)
    · rw [empty_endpoint (by omega) huA hA hR hup hc]; simp
  · exact star_endpoint hk (by omega) huA huR hA hR hup hs

end Lift

/-- A semantic global packet bound with weights in the ratio of the two star
coefficients gives the two-layer tradeoff in rank four. First shift the pair
without losing either layer; the lifted argument does not require saturation. -/
theorem twoLayer_of_globalBound {k w₁ w₂ : ℕ} (hk : 2 ≤ k) (_hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hbal : w₁ * (3*k).choose 4 = w₂ * ((4*k-1).choose 3 - (3*k).choose 3))
    (hglobal : GlobalBound k w₁ w₂) : TwoLayer 4 k := by
  intro A R huA huR hup hno
  obtain ⟨A',R',huA',huR',hup',hno',hca,hcr,hsA,hsR,_⟩ :=
    MaxPair.exists_shifted_saturated (r := 4) (by decide) A R huA huR hup hno
  have hm : 4*k-1 + 1 = 4*k := by omega
  have hn : 4*k-1 - (k-1) = 3*k := by omega
  have h := Lift.shifted_bound hk hm hw₂ (by simpa only [hn] using hbal) hglobal
    huA' huR' hsA hsR hup' hno'
  exact (Nat.mul_le_mul_left _ hca).trans <| h.trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hcr _))

end Erdos1020.Packets
