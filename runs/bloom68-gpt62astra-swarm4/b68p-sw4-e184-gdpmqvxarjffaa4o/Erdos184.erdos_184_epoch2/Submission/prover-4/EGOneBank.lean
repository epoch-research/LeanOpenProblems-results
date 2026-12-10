import Submission.EGRoots
import Submission.EGBase

/-! # A root bank for the vertices with large degree -/

namespace EG.One

variable {V : Type*} [DecidableEq V]

private theorem mem_verts_of_incident {E : Finset (Sym2 V)} {e : Sym2 V} {x : V}
    (he : e ∈ E) (hx : x ∈ e) : x ∈ verts E :=
  Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hx⟩

/-- Every edge is in the image of the ordered pairs of vertices. -/
theorem edge_card_le_square (E : Finset (Sym2 V)) : E.card ≤ (verts E).card * (verts E).card := by
  calc
    E.card ≤ (verts E).sym2.card := Finset.card_le_card fun _ he ↦
      Finset.mem_sym2_iff.mpr fun _ hx ↦ mem_verts_of_incident he hx
    _ ≤ _ := by rw [Finset.sym2_eq_image, ← Finset.card_product]; exact Finset.card_image_le

/-- Sending `r` to `s(x,r)` identifies neighbors with incident edges, including a possible loop. -/
private theorem card_neighbors (E : Finset (Sym2 V)) (x : V) :
    ((verts E).filter (fun r ↦ s(x,r) ∈ E)).card = deg E x := by
  unfold deg
  apply Finset.card_nbij (Sym2.mk x)
  · intro r hr
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).2, Sym2.mem_mk_left x r⟩
  · exact (Sym2.mkEmbedding x).injective.injOn
  · intro e he
    obtain ⟨heE, hxe⟩ := Finset.mem_filter.mp he
    obtain ⟨r, rfl⟩ := Sym2.mem_iff_exists.mp hxe
    exact ⟨r, Finset.mem_filter.mpr ⟨mem_verts_of_incident heE (Sym2.mem_mk_right x r), heE⟩, rfl⟩

private theorem bank_degree {a d : ℕ} (ha : 1024 ≤ a) (hd : a^100 ≤ 64 * (d + 1)^2) :
    a^48 ≤ d := by
  by_contra! h
  have h₄ : 64 < a^4 := (show 64 < a by omega).trans_le (Nat.le_self_pow (by decide) a)
  exact lt_irrefl (a^100) <| calc
    a^100 ≤ 64 * (d + 1)^2 := hd
    _ ≤ 64 * (a^48)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
    _ < a^4 * (a^48)^2 := Nat.mul_lt_mul_of_pos_right h₄ (by positivity)
    _ = a^100 := by rw [← pow_mul, ← pow_add]

/-- Bound the space used by a bank, allowing for the two extra vertices in the last factor. -/
private theorem bank_capacity {k a : ℕ} (ha : 1024 ≤ a) (hk : k ≤ a^70) :
    k * (a^3 * (a^3 + 1) + 1) * (a^3 + 1 + 2) ≤ a^100 := by
  have h₃ : 3 ≤ a^3 := (show 3 ≤ a by omega).trans (Nat.le_self_pow (by decide) a)
  have h₄ : a^3 + 1 + 2 ≤ a^4 := calc
    a^3 + 1 + 2 ≤ a^3 * 2 := by omega
    _ ≤ a^3 * a := Nat.mul_le_mul_left _ (by omega)
    _ = a^4 := (pow_succ a 3).symm
  have h₈ : a^3 * (a^3 + 1) + 1 ≤ a^8 := calc
    a^3 * (a^3 + 1) + 1 ≤ (a^3 + 1)^2 := by rw [pow_two, Nat.add_mul, Nat.one_mul]; omega
    _ ≤ (a^4)^2 := Nat.pow_le_pow_left (by omega) _
    _ = a^8 := (pow_mul a 4 2).symm
  calc
    k * (a^3 * (a^3 + 1) + 1) * (a^3 + 1 + 2) ≤ a^70 * a^8 * a^4 :=
      Nat.mul_le_mul (Nat.mul_le_mul hk h₈) h₄
    _ = a^(70 + 8 + 4) := by rw [pow_add, pow_add a 70 8]
    _ ≤ a^100 := Nat.pow_le_pow_right (by omega) (by decide)

/-- Choose a small bank that gives every designated vertex at least `a^3` root neighbors. -/
theorem get_bank (E : Finset (Sym2 V)) (S : Finset V) (a : ℕ) (ha : 1024 ≤ a)
    (ha1 : a^100 ≤ (verts E).card) (hw : (verts E).card < (2*a)^100)
    (hmin : ∀ x ∈ S, (verts E).card ≤ 64 * (deg E x + 1)^2) :
    ∃ R : Finset V, R ⊆ verts E ∧ R.card^201 ≤ (verts E).card^200 ∧
      R.card * (a^3 * (a^3 + 1) + 1) * (a^3 + 1 + 2) ≤ (verts E).card ∧
      ∀ x ∈ S, a^3 ≤ (R.filter (fun r ↦ s(x,r) ∈ E)).card := by
  let X := verts E
  let N (x : V) := X.filter (fun r ↦ s(x,r) ∈ E)
  have ha₀ : 0 < a := by omega
  have hdeg (x : V) (hx : x ∈ S) : a^48 ≤ deg E x := bank_degree ha (ha1.trans (hmin x hx))
  have hSX : S ⊆ X := by
    intro x hx
    obtain ⟨e, he⟩ := Finset.card_pos.mp ((pow_pos ha₀ 48).trans_le (hdeg x hx))
    exact mem_verts_of_incident (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
  obtain ⟨R, hRX, hsize, hhit⟩ := exists_root_bank_many X (S ∩ X) N ha hw
    (Finset.card_le_card Finset.inter_subset_right) (fun _ _ ↦ Finset.filter_subset _ _)
    (fun x hx ↦ (hdeg x (Finset.mem_inter.mp hx).1).trans_eq (card_neighbors E x).symm)
  refine ⟨R, hRX, ?_, (bank_capacity ha hsize).trans ha1, ?_⟩
  · calc
      R.card^201 ≤ (a^70)^201 := Nat.pow_le_pow_left hsize _
      _ ≤ (a^100)^200 := by
        simpa only [pow_mul] using Nat.pow_le_pow_right ha₀ (by decide : 70*201 ≤ 100*200)
      _ ≤ (verts E).card^200 := Nat.pow_le_pow_left ha1 _
  · intro x hx
    simpa only [N, Finset.inter_filter, Finset.inter_eq_left.mpr hRX] using
      hhit x (Finset.mem_inter.mpr ⟨hx, hSX hx⟩)

end EG.One
