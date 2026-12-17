import subprocess
R = 'repos/google-deepmind/formal-papers-2011'
out = subprocess.run(['gh', 'api', '-X', 'POST', f'{R}/issues/1/comments', '-F', 'body=@comment.md',
                      '--jq', '.html_url'], capture_output=True, text=True)
print(out.stdout.strip() or ('ERROR ' + out.stderr.strip()[:300]))
