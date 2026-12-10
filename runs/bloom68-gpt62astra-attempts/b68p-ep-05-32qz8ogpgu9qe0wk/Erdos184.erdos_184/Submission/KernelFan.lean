import Submission.KernelPath

/-! Closing a family with distinct endpoints using private arms to one root. -/
namespace EG184.Kernel
open Finset

def middle (D : Block) (m : ℕ → ℕ) (v : ℕ) : List ℕ := if v ∈ D then [m v] else []
def arm (r : ℕ) (D : Block) (m : ℕ → ℕ) (v : ℕ) : ES := walkE r (middle D m v ++ [v])

private lemma mem_middle {D : Block} {m : ℕ → ℕ} {v z : ℕ} : z ∈ middle D m v ↔ v ∈ D ∧ z = m v := by
  by_cases h : v ∈ D <;> simp [middle,h]

private lemma arm_rev (r : ℕ) (D : Block) (m : ℕ → ℕ) (v : ℕ) :
    walkE v (middle D m v ++ [r]) = arm r D m v := by
  by_cases h : v ∈ D <;> simp [arm,middle,h,Sym2.eq_swap,Finset.pair_comm]

private lemma first_ne_last (p : Path ℕ) : p.first ≠ p.last := by
  have h := p.simple.notMem; simp at h; exact h.2

lemma closed_fan (r : ℕ) (B D U : Block) (m : ℕ → ℕ)
    (hB : Disjoint B U) (hrB : r ∉ B) (hrU : r ∉ U)
    (hm : ∀ v ∈ D, m v ∈ U) (hi : Set.InjOn m D)
    (p : Path ℕ) (hv : ∀ v ∈ p.vs, v ∈ B) : Circ (p.edges ∪ p.ends.biUnion (arm r D m)) := by
  let a := middle D m p.first
  let b := middle D m p.last
  have hh (x : ℕ) : (middle D m x).Nodup := by by_cases h : x ∈ D <;> simp [middle,h]
  have hU (x z : ℕ) (hz : z ∈ middle D m x) : z ∈ U := by
    obtain ⟨hx,rfl⟩ := mem_middle.mp hz; exact hm _ hx
  have hab : ∀ u ∈ a, ∀ v ∈ b, u ≠ v := by
    intro u hu v hv eq; obtain ⟨hf,rfl⟩ := mem_middle.mp hu; obtain ⟨hl,rfl⟩ := mem_middle.mp hv
    exact first_ne_last p (hi hf hl eq)
  have hmid : (p.vs ++ b).Nodup := List.nodup_append.mpr ⟨p.simple,hh _,fun u hu v hv' eq =>
    Finset.disjoint_left.mp hB (hv _ hu) (eq ▸ hU _ _ hv')⟩
  have hnodes : (a ++ (p.vs ++ b)).Nodup := by
    apply List.nodup_append.mpr; refine ⟨hh _,hmid,?_⟩
    intro u hu v hv'; rcases List.mem_append.mp hv' with hp | hb
    · exact fun eq => Finset.disjoint_left.mp hB (hv _ hp) (eq ▸ hU _ _ hu)
    · exact hab _ hu _ hb
  refine ⟨r, a ++ (p.vs ++ b),List.nodup_cons.mpr ⟨?_,hnodes⟩,?_,?_⟩
  · simp only [List.mem_append, not_or]; exact ⟨fun h => hrU (hU _ _ h),fun h => hrB (hv _ h),fun h => hrU (hU _ _ h)⟩
  · simp only [Path.vs,List.length_append,List.length_cons]; omega
  · have heq : walkE r ((a ++ (p.vs ++ b)) ++ [r]) = arm r D m p.first ∪
          (p.edges ∪ arm r D m p.last) := by
      change walkE r ((a ++ ((p.first::(p.mid ++ [p.last])) ++ b)) ++ [r]) = _
      simp only [List.append_assoc,List.cons_append,List.nil_append]
      rw [walk_cut r a,walk_cut p.first p.mid, arm_rev r D m p.last]
      rfl
    change _ = walkE r _
    rw [heq]; simp [Path.ends,Finset.union_assoc,Finset.union_comm]

/-- Spend the paths as cycles and pay the uncovered body edges singly. -/
theorem spend_fan (endp : EndPaths ℕ) (W : ES) (B : Block) (f : ℕ → ES)
    (hs : Simple W) (hV : verts W ⊆ B)
    (hc : ∀ p : Path ℕ, (∀ v ∈ p.vs, v ∈ B) → Circ (p.edges ∪ p.ends.biUnion f))
    (hd : (B : Set ℕ).PairwiseDisjoint f) (hw : ∀ v ∈ B, Disjoint W (f v)) :
    ∃ C : ES, W ⊆ C ∧ C ⊆ W ∪ B.biUnion f ∧ Pay C (3*B.card) := by
  classical
  obtain ⟨F,hF,hpaths,hends,hcard,hleft⟩ := endp W B hs hV
  let arms (p : Path ℕ) := p.ends.biUnion f
  let cycle (p : Path ℕ) := p.edges ∪ arms p
  have hB {p} (hp : p ∈ F) {v} (hv : v ∈ p.vs) := hV (verts_mono (hF _ hp) (verts_on_path p hv))
  have heB {p} (hp : p ∈ F) : p.ends ⊆ B := by
    intro v hv; apply hB hp
    rcases (by simpa [Path.ends] using hv : v = p.first ∨ v = p.last) with rfl | rfl <;> simp [Path.vs]
  have hwa {p} (hp : p ∈ F) : Disjoint W (arms p) := by
    exact Finset.disjoint_left.mpr fun e he ha => by
      obtain ⟨v,hv,hf⟩ := mem_biUnion.mp ha; exact Finset.disjoint_left.mp (hw _ (heB hp hv)) he hf
  have hca : (F : Set (Path ℕ)).PairwiseDisjoint cycle := by
    intro p hp q hq hn
    apply Finset.disjoint_left.mpr; intro e he he'
    rcases mem_union.mp he with hep | hap <;> rcases mem_union.mp he' with heq | haq
    · exact Finset.disjoint_left.mp (hpaths hp hq hn) hep heq
    · exact Finset.disjoint_left.mp (hwa hq) (hF _ hp hep) haq
    · exact Finset.disjoint_left.mp (hwa hp) (hF _ hq heq) hap
    · obtain ⟨u,hu,hfu⟩ := mem_biUnion.mp hap; obtain ⟨v,hv,hfv⟩ := mem_biUnion.mp haq
      have hne : u ≠ v := fun eq => Finset.disjoint_left.mp (hends hp hq hn) hu (eq ▸ hv)
      exact Finset.disjoint_left.mp (hd (heB hp hu) (heB hq hv) hne) hfu hfv
  have hpay : Pay (F.biUnion cycle) F.card := by
    simpa using Pay.biUnion (ks := fun _ => 1) (fun p hp => Pay.circ (hc p (fun _ => hB hp))) hca
  let L := W \ F.biUnion Path.edges
  have hdl : Disjoint L (F.biUnion cycle) := by
    apply Finset.disjoint_left.mpr; intro e he hy; obtain ⟨hw',hf⟩ := mem_sdiff.mp he
    obtain ⟨p,hp,hc'⟩ := mem_biUnion.mp hy; rcases mem_union.mp hc' with h | h
    · exact hf (mem_biUnion.mpr ⟨p,hp,h⟩)
    · exact Finset.disjoint_left.mp (hwa hp) hw' h
  refine ⟨L ∪ F.biUnion cycle,?_,?_,((Pay.singles L).add hpay hdl).mono ?_⟩
  · intro e he; by_cases hm : e ∈ F.biUnion Path.edges
    · obtain ⟨p,hp,hem⟩ := mem_biUnion.mp hm
      exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_union_left _ hem⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨he,hm⟩)
  · intro e he; rcases mem_union.mp he with he | he
    · exact mem_union_left _ (mem_sdiff.mp he).1
    · obtain ⟨p,hp,he⟩ := mem_biUnion.mp he; rcases mem_union.mp he with he | he
      · exact mem_union_left _ (hF _ hp he)
      · obtain ⟨v,hv,he⟩ := mem_biUnion.mp he
        exact mem_union_right _ (mem_biUnion.mpr ⟨v,heB hp hv,he⟩)
  · change L.card ≤ _ at hleft; omega

end EG184.Kernel
