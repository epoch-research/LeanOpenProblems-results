import Submission.Blueprint
import Submission.LocalCores

/-! Ownership of the outside problem at the terminal family. In particular the
porter does not get any link to a rich outsider, except edges wholly outside. -/

namespace E184.Local

/-- The non-rich outsiders at the *current* cores. -/
def poor (v : Nodes) (e : Edges) (cs : List Nodes) (r : ℕ) : Nodes :=
  (v \ carriers cs) \ RichSet v e cs r

noncomputable def active (v : Nodes) (e : Edges) (cs : List Nodes) (r : ℕ) : Edges :=
  cut e (carriers cs) (poor v e cs r)

noncomputable def outside (v : Nodes) (e : Edges) (cs : List Nodes) : Edges :=
  cut e (v \ carriers cs) (v \ carriers cs)

/-- Everything lifted from the quotient, including the actually consumed internal edges. -/
noncomputable def spent (v : Nodes) (e : Edges) (cs : List Nodes) (r : ℕ) (used : Edges) : Edges :=
  outside v e cs ∪ active v e cs r ∪ used

theorem mem_poor {v : Nodes} {e : Edges} {cs : List Nodes} {r x : ℕ} :
    x ∈ poor v e cs r ↔ (x ∈ v ∧ x ∉ carriers cs) ∧ x ∉ RichSet v e cs r := by
  simp only [poor, Finset.mem_sdiff]

theorem inner_pair {e : Edges} {cs : List Nodes} {x y : ℕ} :
    s(x,y) ∈ inner e cs ↔ s(x,y) ∈ e ∧ ∃ c ∈ cs, x ∈ c ∧ y ∈ c := by
  simp only [Enrich.mem_inner, mem_internal]; tauto

theorem bank_ends {e : Edges} {cs : List Nodes} {x y : ℕ} (he : s(x,y) ∈ inner e cs) :
    x ∈ carriers cs ∧ y ∈ carriers cs := by
  obtain ⟨_, c, hc, hx, hy⟩ := inner_pair.mp he
  exact ⟨sub_carrier hc hx, sub_carrier hc hy⟩

theorem bank_family {v : Nodes} {e : Edges} {cs : List Nodes} {h : ℕ}
    (F : CoreFamily v e h cs) : CoreFamily v (inner e cs) h cs := by
  refine ⟨F.pairwise_disjoint, F.sub, F.two, fun c hc => ?_⟩
  exact expand_transfer (F.expansion c hc) (fun _ hx _ hy he => inner_pair.mpr ⟨he, c, hc, hx, hy⟩)

theorem bank_eq (e : Edges) (cs : List Nodes) : inner e cs = inner (inner e cs) cs := by
  ext z
  induction z using Sym2.inductionOn with
  | _ x y => simp only [inner_pair]; tauto

private theorem disjoint_pairs {e f : Edges}
    (h : ∀ x y, s(x,y) ∈ e → s(x,y) ∈ f → False) : Disjoint e f := by
  apply Finset.disjoint_left.mpr
  intro z
  induction z using Sym2.inductionOn with
  | _ x y => exact h x y

private theorem empty_pairs {e : Edges} (h : ∀ x y, s(x,y) ∉ e) : e = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z
  induction z using Sym2.inductionOn with
  | _ x y => exact h x y

theorem active_not_inside {v : Nodes} {e : Edges} {cs : List Nodes} {r x y : ℕ}
    (hx : x ∈ carriers cs) (hy : y ∈ carriers cs) : s(x,y) ∉ active v e cs r := by
  intro he
  rcases (mem_cut_pair.mp he).2 with ⟨_, h⟩ | ⟨_, h⟩
  · exact (mem_poor.mp h).1.2 hy
  · exact (mem_poor.mp h).1.2 hx

theorem active_not_outside {v : Nodes} {e : Edges} {cs : List Nodes} {r x y : ℕ}
    (hx : x ∉ carriers cs) (hy : y ∉ carriers cs) : s(x,y) ∉ active v e cs r := by
  intro he
  rcases (mem_cut_pair.mp he).2 with ⟨h, _⟩ | ⟨h, _⟩
  · exact hx h
  · exact hy h

theorem active_bank (v : Nodes) (e : Edges) (cs : List Nodes) (r : ℕ) :
    Disjoint (active v e cs r) (inner e cs) := disjoint_pairs (fun _ _ ha hb =>
      active_not_inside (bank_ends hb).1 (bank_ends hb).2 ha)

theorem outside_bank (v : Nodes) (e : Edges) (cs : List Nodes) :
    Disjoint (outside v e cs) (inner e cs) := disjoint_pairs (fun _ _ ho hb =>
      (Finset.mem_sdiff.mp (mem_internal.mp ho).2.1).2 (bank_ends hb).1)

theorem outside_active (v : Nodes) (e : Edges) (cs : List Nodes) (r : ℕ) :
    Disjoint (outside v e cs) (active v e cs r) := disjoint_pairs (fun _ _ ho =>
      active_not_outside (Finset.mem_sdiff.mp (mem_internal.mp ho).2.1).2
        (Finset.mem_sdiff.mp (mem_internal.mp ho).2.2).2)

private theorem active_outside_empty (v : Nodes) (e : Edges) (cs : List Nodes) (r : ℕ) :
    cut (active v e cs r) (v \ carriers cs) (v \ carriers cs) = ∅ := by
  apply empty_pairs
  intro x y h
  obtain ⟨ha, hx, hy⟩ := mem_internal.mp h
  exact active_not_outside (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).2 ha

private theorem active_bank_empty (v : Nodes) (e : Edges) (cs : List Nodes) (r : ℕ) :
    inner (active v e cs r) cs = ∅ := by
  apply empty_pairs
  intro x y h
  exact active_not_inside (bank_ends h).1 (bank_ends h).2 (inner_pair.mp h).1

/-- Count a cut to a union of classes by their separate degree tests. -/
private theorem cut_list_bound {e : Edges} {cs : List Nodes} {Z : Nodes} {r : ℕ}
    (hd : Disjoint Z (carriers cs)) (hb : ∀ c ∈ cs, ∀ y ∈ Z, (nbrs c e y).card ≤ r) :
    (cut e (carriers cs) Z).card ≤ (cs.length * r) * Z.card := by
  induction cs with
  | nil => simp [carriers, cut]
  | cons c cs ih =>
    change Disjoint Z (c ∪ carriers cs) at hd
    have h1 := card_cut_le_of_degree_le (hd.mono_right Finset.subset_union_left)
      (hb c List.mem_cons_self)
    rw [cut_comm e Z c] at h1
    have ht := ih (hd.mono_right Finset.subset_union_right) (fun c hc => hb c (List.mem_cons_of_mem _ hc))
    change (cut e (c ∪ carriers cs) Z).card ≤ ((cs.length+1)*r)*Z.card
    rw [cut_union_left]
    calc _ ≤ (cut e c Z).card + (cut e (carriers cs) Z).card := Finset.card_union_le ..
         _ ≤ r * Z.card + (cs.length*r)*Z.card := Nat.add_le_add h1 ht
         _ = _ := by ring

private theorem active_budget {v : Nodes} {e : Edges} {cs : List Nodes} {q : ℕ}
    (hk : cs.length ≤ q) (hq : 0 < q) :
    (active v e cs (v.card/q^30)).card * q^20 ≤ v.card^2 := by
  let r := v.card/q^30
  let Z := poor v e cs r
  have hzv : Z ⊆ v := fun _ hy => (mem_poor.mp hy).1.1
  have hd : Disjoint Z (carriers cs) := Finset.disjoint_left.mpr (fun _ hy => (mem_poor.mp hy).1.2)
  have hb (c : Nodes) (hc : c ∈ cs) (y : ℕ) (hy : y ∈ Z) : (nbrs c e y).card ≤ r := by
    obtain ⟨⟨hyv, hys⟩, hyn⟩ := mem_poor.mp hy
    exact (Nat.lt_of_not_ge (fun h => hyn (Enrich.mem_rich.mpr ⟨hyv, hys, c, hc, h⟩))).le
  calc (cut e (carriers cs) Z).card * q^20 ≤ ((cs.length*r)*Z.card)*q^20 :=
           Nat.mul_le_mul_right _ (cut_list_bound hd hb)
       _ ≤ ((q*r)*v.card)*q^20 := by gcongr
       _ = (r*q^21)*v.card := by ring
       _ ≤ (r*q^30)*v.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left r (Nat.pow_le_pow_right hq (by decide)))
       _ ≤ v.card^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)

/-- Both types of quotient edges are charged, disjointly, to the original CFS remainder. -/
private theorem quotient_charge {v : Nodes} {e : Edges} {cs cs₀ : List Nodes} {r : ℕ}
    (hsub : inner e cs₀ ⊆ inner e cs) :
    (outside v e cs).card + (active v e cs r).card ≤ (e \ inner e cs₀).card := by
  rw [← Finset.card_union_of_disjoint (outside_active v e cs r)]
  apply Finset.card_le_card
  intro z hz
  rcases Finset.mem_union.mp hz with ho | ha
  · exact Finset.mem_sdiff.mpr ⟨cut_subset _ _ _ ho, fun hi =>
      Finset.disjoint_left.mp (outside_bank v e cs) ho (hsub hi)⟩
  · exact Finset.mem_sdiff.mpr ⟨cut_subset _ _ _ ha, fun hi =>
      Finset.disjoint_left.mp (active_bank v e cs r) ha (hsub hi)⟩

/-- Apply the porter before deciding which internal edges are left for the dense solver. -/
theorem compress (porter : PorterSolver) {v : Nodes} {e : Edges} {cs cs₀ : List Nodes} {q : ℕ}
    (hg : IsGraph v e) (F : CoreFamily v e (v.card/q) cs) (hsub : inner e cs₀ ⊆ inner e cs)
    (hk : cs.length ≤ q) (hq : 1000 ≤ q) (hN : q^100 ≤ v.card) :
    ∃ w f, IsGraph w f ∧ 4*w.card + (carriers cs).card ≤ 4*v.card ∧
      f.card ≤ (e \ inner e cs₀).card ∧ ∀ p, HasParts f p →
        ∃ used ⊆ inner e cs, (∀ z ∈ v, (nbrs v used z).card ≤ (v.card/q)/2) ∧
        HasParts (spent v e cs (v.card/q^30) used) (p + porter.choose*(carriers cs).card) := by
  let r := v.card/q^30
  obtain ⟨w, f, hw, horder, _, _, hf, lift⟩ := porter.choose_spec v (inner e cs) (active v e cs r)
    (outside v e cs) cs q (fun {_ _} he => hg (inner_sub e cs he)) (fun {_ _} he => hg (cut_subset _ _ _ he))
    (graph_internal hg _) (bank_family F) (bank_eq e cs) (active_bank ..) (active_outside_empty ..)
    (active_bank_empty ..) hq hN (active_budget hk (by omega))
  exact ⟨w, f, hw, horder, hf.trans (quotient_charge hsub), lift⟩

end E184.Local
