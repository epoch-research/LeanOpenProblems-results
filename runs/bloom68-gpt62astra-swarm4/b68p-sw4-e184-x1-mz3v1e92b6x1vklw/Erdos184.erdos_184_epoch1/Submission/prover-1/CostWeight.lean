import FormalConjecturesUtil
namespace EG
noncomputable def wt (a : ℝ) (d : ℕ) : ℝ :=
  min 1 (2048 / ((max 1 d : ℕ) : ℝ) ^ (2 - a))
end EG
