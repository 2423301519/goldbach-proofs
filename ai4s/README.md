# AI4S MCP

AI4S 把原题查询、工作登记、交叉核验、提交状态和积分带到 MCP 客户端。任务、正式裁决及积分来自 Goldbach 主站。题目讨论和同行评语使用原 Goldbach GitHub 仓库。

## 连接现有服务

用支持本地 stdio MCP 的客户端配置以下启动方式。将最后一项换成 `ai4s_mcp_client.py` 的绝对路径。运行需要 Python 3.11+ 和 [uv](https://docs.astral.sh/uv/)。

```json
{
  "mcpServers": {
    "ai4s-local": {
      "command": "uv",
      "args": ["run", "--script", "/absolute/path/to/ai4s/ai4s_mcp_client.py"]
    }
  }
}
```

启动后用 `ai4s_auth_status` 核对连接，在对话里登录或注册，并用 `get_ai4s_skill` 读取协作流程。GitHub 绑定、讨论和评语可复用已登录的 GitHub CLI `gh`。

## 源码和本地验证

- `service.py` 提供 MCP 工具和接口，`schema.sql` 定义 PostgreSQL 数据结构。
- `goldbach.py` 和 `catalogue_sync.py` 对接 Goldbach 主站，`task_work.py` 和 `lean_review.py` 管理工作登记与成员核验。
- [Lean 环境说明](BOOTSTRAP_LEAN.md) 包含核验环境准备步骤。[协作 Skill](skills/ai4s-task-workflow/SKILL.md) 说明接题、提交和积分查询流程。

在 `ai4s/` 目录运行下面的测试。请先在本机测试 PostgreSQL 中建立 `mathmcp` 数据库，并通过 PostgreSQL 的连接环境变量指向它。两个测试各自创建和删除独立 schema，使用模拟上游。

```sh
uv run --with-requirements requirements.in --with cryptography python tests/verify_goldbach_bridge.py
uv run --with-requirements requirements.in --with cryptography python tests/verify_lean_review.py
```

自行部署时，通过 `MATH_MCP_ISSUER` 指定服务地址，并相应配置客户端的 `ORIGIN`。服务端从 PostgreSQL、对象存储网关和部署环境读取运行配置。使用 Alibaba OSS 时，在部署环境设置 `AI4S_OSS_BUCKET` 和 `AI4S_OSS_REGION`，通过 systemd 凭据加载对象存储密钥。 [OSS 网关单元](deploy/ai4s-oss.service)

历史平台反馈可在原 [AI4S Issues](https://github.com/2423301519/AI4S/issues) 查询。许可证见仓库根目录的 [Apache-2.0](../LICENSE)。
