# A14 独立复核入口

**主张。** [PLANE_A14.md](PLANE_A14.md) 给出全平面平稳简单点过程的精确端点构造。$\eta=1$，有序二阶阶乘矩为 $\pi^{-2}{\bf1}_{|x-y|>1}dx\,dy$，接触质量为零。归一化强度的充要区间因而为 $(0,1]$。本交接供独立评审，不主张平移遍历或固定势 Gibbs 实现，不涉及一般核分类或其他维度，亦未据此判定文献优先权。

## 命令

从工作区根目录以普通 Python 3.10 以上运行，不使用优化参数。哈希只读检查、带 Lean 的快速检查和完整复算分别为

    py -3 -B TwoPoint_A/auditA14.py --hashes
    py -3 -B TwoPoint_A/auditA14.py --quick --lean
    py -3 -B TwoPoint_A/auditA14.py --lean

最后一项省去 --lean 即只需标准 Python 库。若希望将核验拆开，可以单独运行以下命令。

    py -3 -B TwoPoint_A/experiments/algebra14.py
    py -3 -B TwoPoint_A/experiments/volterra13.py
    py -3 -B TwoPoint_A/experiments/certA14.py
    py -3 -B lean_step.py TwoPoint_A/TwoPoint/EndpointA14.lean

主程序会自行调用参数与尾的分数核验，另外两项 Python 检验分别验证插值等代数和卷积逆常数。主程序默认分两进程计算，可加 --serial。入口从整数表重建，不读取浮点结果、拟合表或计算缓存。默认模式下的实测完整记录见 [A14.log](A14.log)，退出 0，用时 295 秒。中间输出由父进程合并，重算时计时可变。入口会核对上两轮清单的固定哈希和所有文件。A14.sha256 的哈希见公告板。

## 审稿核对顺序

1. 核对 [主文](PLANE_A14.md) 第 1、2 节。旋转只恢复角度，独立行相位决定异行项，固定 $as=\pi$ 是混合不偏置的关键。记录在整平面共享，各行条件独立。允许非遍历，这与题设平稳性的量词一致。行内使用可数选择的双向匹配和随机块，直接给出全局律，不依赖有限窗口的相容推断。
2. 核对 [MOMENT_A13.md](MOMENT_A13.md) 与 [TABLE_A14.md](TABLE_A14.md) 第 1 节。转移质量是精确实数 $\gamma_0/\Delta$。它改变的仅是位移分布。求值时用有理上界包围整个转移效应。计算 520 以内先处理原表，520 以外使用已经消去两矩的律。注意短侧在 $1<r<A$ 的额外项。
3. 核对 [TABLE_A14.md](TABLE_A14.md) 第 2 至 4 节。重点是跨行两次积分 (F1)、五阶导数变差对插值误差的局部控制、两次插值的放大系数、半径平方因子和向上舍入。同行原函数在支撑外的值用 $1$ 与 $r-k\mathbb Ea$。复用的样条公式见 [BOUNDS_A12.md](BOUNDS_A12.md)。
4. 核对 [TAIL_A14.md](TAIL_A14.md)。检查 $R=r\mp z$ 或 $r\mp d$，Bessel 二次原函数的剩余积分，及两阶漂移恰好消失。此处仅对初始律做尾估计。
5. 核对 [VOLTERRA_A13.md](VOLTERRA_A13.md) 和主文第 4、5 节。误差组合范数上界 $266\cdot10^{-6}$，低于 $mD/32>292\cdot10^{-6}$。近段和远段使用两个不重叠标签的预留量。验证 $k/N\le2$、每单位段至多一次采样、无穷符号混合确实有非负剩余概率。最终 (3) 消去全部误差，强度不变。
6. [Lean 原始日志](A14_Lean.log) 含 8 条声明的公理。模块证明整除计数、有限部分和预算、二阶差分消去仿射函数及几何级数代数。整数数据与区间计算由 Python 完成。分析估计、无限求和和概率延拓是纸笔证明，未做全篇 Lean 形式化。

**附加诊断。** [spot14.py](experiments/spot14.py) 用 mpmath 在七个参数上直接从正的样条分量和双曲代换求积，检查 $G,C_1,C_2$，实测输出见 [A14_spot.log](A14_spot.log)。它与生产表共享输入和网格实现，采用另一套积分公式，不提供独立严格证明。探索脚本 [base2_14.py](experiments/base2_14.py) 和 [pack14.py](experiments/pack14.py) 使用 NumPy、SciPy，在 experiments 目录运行，第二项参数为 fit14_base_0.045_2.npz。探索会写本地试算文件。求解器和取整可能给出其他表，证明只使用 mixA14.json，清单外的候选、临时缓存均不参与。
