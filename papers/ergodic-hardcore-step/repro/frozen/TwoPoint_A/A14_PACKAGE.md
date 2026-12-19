# A14 平面单位硬核阶跃端点复核包

解压后先读 [主文](TwoPoint_A/PLANE_A14.md) 和 [复查说明](TwoPoint_A/AUDIT_A14.md)。本包只含审查所需的 A12 至 A14 快照、两个 Lean 文件和针对性检查入口。旧快照的历史审计脚本还会追溯至更旧版本，不用于本次复算。

## 从本文件所在目录复算

Python 3.10 或更高版本，不加优化选项。Windows 可将 python 换成 py -3。

    python -B TwoPoint_A/auditA14.py --hashes
    python -B TwoPoint_A/auditA14.py

第二条会从 274 条整数记录重算完整数值证书，常需数分钟。它不依赖第三方包。全区间函数界的推导、无穷尾、测度存在性及精确消差见主文与附录。独立审查仍需核对数学证明和程序的一致性。

可选的小型 Lean 验证使用 Lean 4.19.0 与 Lake。若已安装对应工具链，在 TwoPoint_A 目录运行以下两条。

    lake build TwoPoint.Law
    lake env lean TwoPoint/EndpointA14.lean

也可先完成第一条，再从本文件所在目录运行

    python -B TwoPoint_A/auditA14.py --quick --lean

公理输出见 [A14_Lean.log](TwoPoint_A/A14_Lean.log)。8 条 Lean 定理仅覆盖代数与计数。本构造采用允许非遍历的平稳全平面混合，不要求每个条件分量单独符合阶跃。

冻结的 A14.sha256 的 SHA-256 应为 ea85b97eb70a125adac00eb4a2674f524a93ce959c88be66eb3d77cd814bbc52。
