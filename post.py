import json, subprocess
d = json.load(open('replies.json'))
R = 'repos/google-deepmind/formal-papers-2011'
def api(*a):
    out = subprocess.run(['gh', 'api', *a, '--jq', '.html_url'], capture_output=True, text=True)
    print(out.stdout.strip() or ('ERROR ' + out.stderr.strip()[:300]))
api('-X', 'PATCH', f'{R}/pulls/1', '-F', 'body=@pr_body.md')
for x in d['review_replies']:
    api('-X', 'POST', f"{R}/pulls/1/comments/{x['id']}/replies", '-f', f"body={x['body']}")
api('-X', 'POST', f'{R}/issues/1/comments', '-f', f"body={d['issue_comment']}")
